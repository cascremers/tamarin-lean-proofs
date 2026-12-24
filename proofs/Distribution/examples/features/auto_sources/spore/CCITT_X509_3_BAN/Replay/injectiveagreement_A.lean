-- The replay of Tamarin's trace for lemma `injectiveagreement_A` of `examples/features/auto-sources/spore/CCITT_X509_3_BAN.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.spore.CCITT_X509_3_BAN.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.spore.CCITT_X509_3_BAN.ReplayModel

set_option tamarin.corpusLemmas true

namespace CcittX509_3_BAN.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 0), (⟨"X", .pub⟩, .pub "$B")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 4), (⟨"X", .pub⟩, .pub "$A")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 8), (⟨"X", .pub⟩, .pub "$B.1")]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"Ya", .fresh⟩, .fresh 14), (⟨"ltkA", .fresh⟩, .fresh 4), (⟨"ltkB", .fresh⟩, .fresh 8), (⟨"na", .fresh⟩, .fresh 12), (⟨"xa", .fresh⟩, .fresh 13), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B.1")]
def i4 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [11, 6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 8), (⟨"U", .pub⟩, .pub "$B.1")]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [10])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"Ya", .fresh⟩, .fresh 22), (⟨"ltkA", .fresh⟩, .fresh 4), (⟨"ltkB", .fresh⟩, .fresh 0), (⟨"na", .fresh⟩, .fresh 20), (⟨"xa", .fresh⟩, .fresh 21), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i6 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [3, 6])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .app "pair" [.fresh 20, .app "pair" [.pub "$B", .app "pair" [.fresh 21, .app "pair" [.app "aenc" [.fresh 22, .app "pk" [.fresh 0]], .app "pair" [.app "h" [.app "pair" [.fresh 20, .app "pair" [.pub "$B", .app "pair" [.fresh 21, .app "aenc" [.fresh 22, .app "pk" [.fresh 0]]]]]], .app "sign" [.app "h" [.app "pair" [.fresh 20, .app "pair" [.pub "$B", .app "pair" [.fresh 21, .app "aenc" [.fresh 22, .app "pk" [.fresh 0]]]]]], .fresh 4]]]]]]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"Yb", .fresh⟩, .fresh 30), (⟨"ltkA", .fresh⟩, .fresh 4), (⟨"ltkB", .fresh⟩, .fresh 0), (⟨"nb", .fresh⟩, .fresh 28), (⟨"xb", .fresh⟩, .fresh 29), (⟨"Ya", .msg⟩, .fresh 22), (⟨"na", .msg⟩, .fresh 20), (⟨"x", .msg⟩, .pub "$A"), (⟨"xa", .msg⟩, .fresh 21), (⟨"B", .pub⟩, .pub "$B")]
def i8 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [27, 7, 2])⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "pair" [.pub "$B.1", .app "pair" [.pub "?nb.1", .app "pair" [.pub "$A", .app "pair" [.fresh 12, .app "pair" [.fresh 29, .app "pair" [.app "aenc" [.fresh 30, .app "pk" [.fresh 4]], .app "pair" [.app "h" [.app "pair" [.pub "$B.1", .app "pair" [.pub "?nb.1", .app "pair" [.pub "$A", .app "pair" [.fresh 12, .app "pair" [.fresh 29, .app "aenc" [.fresh 30, .app "pk" [.fresh 4]]]]]]]], .app "sign" [.app "h" [.app "pair" [.pub "$B.1", .app "pair" [.pub "?nb.1", .app "pair" [.pub "$A", .app "pair" [.fresh 12, .app "pair" [.fresh 29, .app "aenc" [.fresh 30, .app "pk" [.fresh 4]]]]]]]], .fresh 8]]]]]]]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"Ya", .fresh⟩, .fresh 14), (⟨"ltkA", .fresh⟩, .fresh 4), (⟨"ltkB", .fresh⟩, .fresh 8), (⟨"na", .fresh⟩, .fresh 12), (⟨"xa", .fresh⟩, .fresh 13), (⟨"Yb", .msg⟩, .fresh 30), (⟨"nb", .msg⟩, .pub "?nb.1"), (⟨"xb", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B.1")]
def i10 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [11, 6, 16, 35])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "pair" [.pub "$B", .app "pair" [.fresh 28, .app "pair" [.pub "$A", .app "pair" [.fresh 20, .app "pair" [.fresh 29, .app "pair" [.app "aenc" [.fresh 30, .app "pk" [.fresh 4]], .app "pair" [.app "h" [.app "pair" [.pub "$B", .app "pair" [.fresh 28, .app "pair" [.pub "$A", .app "pair" [.fresh 20, .app "pair" [.fresh 29, .app "aenc" [.fresh 30, .app "pk" [.fresh 4]]]]]]]], .app "sign" [.app "h" [.app "pair" [.pub "$B", .app "pair" [.fresh 28, .app "pair" [.pub "$A", .app "pair" [.fresh 20, .app "pair" [.fresh 29, .app "aenc" [.fresh 30, .app "pk" [.fresh 4]]]]]]]], .fresh 0]]]]]]]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"Ya", .fresh⟩, .fresh 22), (⟨"ltkA", .fresh⟩, .fresh 4), (⟨"ltkB", .fresh⟩, .fresh 0), (⟨"na", .fresh⟩, .fresh 20), (⟨"xa", .fresh⟩, .fresh 21), (⟨"Yb", .msg⟩, .fresh 30), (⟨"nb", .msg⟩, .fresh 28), (⟨"xb", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i12 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [3, 6, 24, 39])⟩
def s12 : ExecTrace := runStep transition s11 i12

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig CcittX509_3_BAN.Register_pk.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig CcittX509_3_BAN.Register_pk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig CcittX509_3_BAN.Register_pk.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig CcittX509_3_BAN.A_send_1.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig CcittX509_3_BAN.Reveal_ltk.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig CcittX509_3_BAN.A_send_1.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.pub "$A", .app "pair" [.app "fst" [.app "snd" [.sent 25]], .app "pair" [.pub "$B", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 25]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 25]]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 25]]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 25]]]]]]]]]]]]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig CcittX509_3_BAN.B_receive_1.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "pair" [.pub "$B.1", .app "pair" [.pub "?nb.1", .app "pair" [.pub "$A", .app "pair" [.app "fst" [.app "snd" [.sent 17]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 33]]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 33]]]]]], .app "pair" [.app "h" [.app "pair" [.pub "$B.1", .app "pair" [.pub "?nb.1", .app "pair" [.pub "$A", .app "pair" [.app "fst" [.app "snd" [.sent 17]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 33]]]]], .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 33]]]]]]]]]]]], .app "sign" [.app "h" [.app "pair" [.pub "$B.1", .app "pair" [.pub "?nb.1", .app "pair" [.pub "$A", .app "pair" [.app "fst" [.app "snd" [.sent 17]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 33]]]]], .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 33]]]]]]]]]]]], .sent 19]]]]]]]]) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig CcittX509_3_BAN.A_send_2.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "pair" [.pub "$B", .app "pair" [.app "fst" [.app "snd" [.sent 33]], .app "pair" [.pub "$A", .app "pair" [.app "fst" [.app "snd" [.sent 25]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 33]]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 33]]]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 33]]]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 33]]]]]]]]]]]]]]) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig CcittX509_3_BAN.A_send_2.deep bs12 (by native_decide) (by native_decide))

theorem reachable : s12.Reachable transition := r12

theorem linear : Linear TamarinDyLean.DFact s12 := linear_of_nodup s12 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s12).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s12 CcittX509_3_BAN.injectiveagreement_A.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s12))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s12 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ CcittX509_3_BAN.injectiveagreement_A := fun h => TamarinDyLean.ev_false (actionAt_iff s12) (by native_decide) (((semantics_iff CcittX509_3_BAN.injectiveagreement_A.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s12 reachable linear restrictions_hold)
end CcittX509_3_BAN.Replay
