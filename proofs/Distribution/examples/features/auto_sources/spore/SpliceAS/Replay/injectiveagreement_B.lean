-- The replay of Tamarin's trace for lemma `injectiveagreement_B` of `examples/features/auto-sources/spore/SpliceAS.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.spore.SpliceAS.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.spore.SpliceAS.ReplayModel

set_option tamarin.corpusLemmas true

namespace SpliceAS.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "?x", .app "pair" [.pub "$U", .pub "?n"]]] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "?x.1", .app "pair" [.pub "$S", .pub "?n.1"]]] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 4), (⟨"U", .pub⟩, .pub "$S")]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 8), (⟨"U", .pub⟩, .pub "AS")]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ltkAS", .fresh⟩, .fresh 8), (⟨"ltkY", .fresh⟩, .fresh 4), (⟨"n", .msg⟩, .pub "?n.1"), (⟨"x", .msg⟩, .pub "?x.1"), (⟨"y", .msg⟩, .pub "$S")]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [3, 10, 7])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 14), (⟨"U", .pub⟩, .pub "$U")]
def i6 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ltkC", .fresh⟩, .fresh 14), (⟨"n1", .fresh⟩, .fresh 18), (⟨"C", .pub⟩, .pub "$U"), (⟨"S", .pub⟩, .pub "$S.1")]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [16])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "$U", .app "pair" [.pub "$S", .fresh 18]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"ltkAS", .fresh⟩, .fresh 8), (⟨"ltkY", .fresh⟩, .fresh 4), (⟨"n", .msg⟩, .fresh 18), (⟨"x", .msg⟩, .pub "$U"), (⟨"y", .msg⟩, .pub "$S")]
def i9 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [23, 10, 7])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "pair" [.pub "AS", .app "pair" [.pub "$U", .app "pair" [.fresh 18, .app "pair" [.app "pk" [.fresh 4], .app "sign" [.app "pair" [.pub "Key", .app "pair" [.pub "AS", .app "pair" [.pub "$U", .app "pair" [.fresh 18, .app "pk" [.fresh 4]]]]], .fresh 8]]]]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"ltkAS", .fresh⟩, .fresh 8), (⟨"ltkY", .fresh⟩, .fresh 14), (⟨"n", .msg⟩, .pub "?n"), (⟨"x", .msg⟩, .pub "?x"), (⟨"y", .msg⟩, .pub "$U")]
def i11 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [1, 10, 17])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"l", .fresh⟩, .fresh 31), (⟨"ltkAS", .fresh⟩, .fresh 8), (⟨"ltkC", .fresh⟩, .fresh 14), (⟨"n1", .fresh⟩, .fresh 18), (⟨"n2", .fresh⟩, .fresh 32), (⟨"t", .fresh⟩, .fresh 30), (⟨"pkS", .msg⟩, .app "pk" [.fresh 4]), (⟨"C", .pub⟩, .pub "$U"), (⟨"S", .pub⟩, .pub "$S.1")]
def i12 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [27, 20, 11, 16])⟩
def s12 : ExecTrace := runStep transition s11 i12
def i13 : transition.Input := ⟨.isend, (.app "pair" [.pub "$U", .app "pair" [.pub "$S", .app "pair" [.fresh 30, .app "pair" [.fresh 31, .app "pair" [.app "aenc" [.app "pair" [.pub "4", .fresh 32], .app "pk" [.fresh 4]], .app "sign" [.app "pair" [.pub "3", .app "pair" [.pub "$U", .app "pair" [.fresh 30, .app "pair" [.fresh 31, .app "aenc" [.app "pair" [.pub "4", .fresh 32], .app "pk" [.fresh 4]]]]]], .fresh 14]]]]]] : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"ltkS", .fresh⟩, .fresh 4), (⟨"n3", .fresh⟩, .fresh 38), (⟨"c", .msg⟩, .pub "$U"), (⟨"l", .msg⟩, .fresh 31), (⟨"ltkC", .msg⟩, .fresh 14), (⟨"n2", .msg⟩, .fresh 32), (⟨"t", .msg⟩, .fresh 30), (⟨"S", .pub⟩, .pub "$S")]
def i14 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [37, 6])⟩
def s14 : ExecTrace := runStep transition s13 i14
def i15 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "$S", .app "pair" [.pub "$U", .fresh 38]]] : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"ltkAS", .fresh⟩, .fresh 8), (⟨"ltkY", .fresh⟩, .fresh 14), (⟨"n", .msg⟩, .fresh 38), (⟨"x", .msg⟩, .pub "$S"), (⟨"y", .msg⟩, .pub "$U")]
def i16 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [43, 10, 17])⟩
def s16 : ExecTrace := runStep transition s15 i16
def i17 : transition.Input := ⟨.isend, (.app "pair" [.pub "AS", .app "pair" [.pub "$S", .app "pair" [.fresh 38, .app "pair" [.app "pk" [.fresh 14], .app "sign" [.app "pair" [.pub "Key", .app "pair" [.pub "AS", .app "pair" [.pub "$S", .app "pair" [.fresh 38, .app "pk" [.fresh 14]]]]], .fresh 8]]]]] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"ltkAS", .fresh⟩, .fresh 8), (⟨"ltkS", .fresh⟩, .fresh 4), (⟨"n3", .fresh⟩, .fresh 38), (⟨"AS", .msg⟩, .pub "AS"), (⟨"c", .msg⟩, .pub "$U"), (⟨"l", .msg⟩, .fresh 31), (⟨"ltkC", .msg⟩, .fresh 14), (⟨"n2", .msg⟩, .fresh 32), (⟨"t", .msg⟩, .fresh 30), (⟨"S", .pub⟩, .pub "$S")]
def i18 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [47, 40, 11, 6])⟩
def s18 : ExecTrace := runStep transition s17 i18

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "Req", .app "pair" [.pub "?x", .app "pair" [.pub "$U", .pub "?n"]]]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "Req", .app "pair" [.pub "?x.1", .app "pair" [.pub "$S", .pub "?n.1"]]]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig SpliceAS.Register_pk.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig SpliceAS.Register_pk.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig SpliceAS.AS_send_key.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig SpliceAS.Register_pk.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig SpliceAS.C_to_AS.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.pub "Req", .app "pair" [.pub "$U", .app "pair" [.pub "$S", .app "snd" [.app "snd" [.app "snd" [.sent 21]]]]]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig SpliceAS.AS_send_key.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.pub "AS", .app "pair" [.pub "$U", .app "pair" [.app "snd" [.app "snd" [.app "snd" [.sent 21]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 13]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 25]]]]]]]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig SpliceAS.AS_send_key.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig SpliceAS.C_to_S.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.app "pair" [.pub "$U", .app "pair" [.pub "$S", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 35]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 35]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 35]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 35]]]]]]]]]]) _ (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig SpliceAS.S_to_AS.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.app "pair" [.pub "Req", .app "pair" [.pub "$S", .app "pair" [.pub "$U", .app "snd" [.app "snd" [.app "snd" [.sent 41]]]]]]) _ (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig SpliceAS.AS_send_key.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "pair" [.pub "AS", .app "pair" [.pub "$S", .app "pair" [.app "snd" [.app "snd" [.app "snd" [.sent 41]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 29]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 45]]]]]]]]) _ (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig SpliceAS.S_to_C.deep bs18 (by native_decide) (by native_decide))

theorem reachable : s18.Reachable transition := r18

theorem linear : Linear TamarinDyLean.DFact s18 := linear_of_nodup s18 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s18).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s18 SpliceAS.injectiveagreement_B.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s18))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s18 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ SpliceAS.injectiveagreement_B := fun h => TamarinDyLean.ev_false (actionAt_iff s18) (by native_decide) (((semantics_iff SpliceAS.injectiveagreement_B.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s18 reachable linear restrictions_hold)
end SpliceAS.Replay
