-- The replay of Tamarin's trace for lemma `Secrecy` of `examples/features/auto-sources/spore/CCITT_X509_3.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.spore.CCITT_X509_3.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.spore.CCITT_X509_3.ReplayModel

set_option tamarin.corpusLemmas true

namespace CcittX509_3.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "?m" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 2), (⟨"X", .pub⟩, .pub "$B")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 6), (⟨"X", .pub⟩, .pub "$A")]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 10), (⟨"X", .pub⟩, .pub "$A.1")]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"pubkey", .msg⟩, .app "pk" [.fresh 6]), (⟨"X", .pub⟩, .pub "$A")]
def i5 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"Ya", .fresh⟩, .fresh 19), (⟨"ltkA", .fresh⟩, .fresh 6), (⟨"ltkB", .fresh⟩, .fresh 2), (⟨"na", .fresh⟩, .fresh 17), (⟨"ta", .fresh⟩, .fresh 16), (⟨"xa", .fresh⟩, .fresh 18), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i6 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [5, 8])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 23), (⟨"X", .pub⟩, .pub "$B.1")]
def i7 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"Ya", .fresh⟩, .fresh 30), (⟨"ltkA", .fresh⟩, .fresh 2), (⟨"ltkB", .fresh⟩, .fresh 23), (⟨"na", .fresh⟩, .fresh 28), (⟨"ta", .fresh⟩, .fresh 27), (⟨"xa", .fresh⟩, .fresh 29), (⟨"A", .pub⟩, .pub "$B"), (⟨"B", .pub⟩, .pub "$B.1")]
def i8 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [26, 4])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 23), (⟨"U", .pub⟩, .pub "$B.1")]
def i9 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [25])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"Ya", .fresh⟩, .fresh 39), (⟨"ltkA", .fresh⟩, .fresh 10), (⟨"ltkB", .fresh⟩, .fresh 2), (⟨"na", .fresh⟩, .fresh 37), (⟨"ta", .fresh⟩, .fresh 36), (⟨"xa", .fresh⟩, .fresh 38), (⟨"A", .pub⟩, .pub "$A.1"), (⟨"B", .pub⟩, .pub "$B")]
def i10 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [5, 12])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "pair" [.pub "$B.1", .app "pair" [.pub "?tb.1", .app "pair" [.app "h" [.app "pair" [.pub "$B", .app "pair" [.pub "?tb", .app "pair" [.pub "?nb", .app "pair" [.pub "$A", .app "pair" [.fresh 17, .app "pair" [.pub "?xb", .app "aenc" [.pub "?m", .app "pk" [.fresh 6]]]]]]]]], .app "pair" [.pub "$B", .app "pair" [.fresh 28, .app "pair" [.pub "?xb.1", .app "pair" [.app "aenc" [.fresh 39, .app "pk" [.fresh 2]], .app "pair" [.app "h" [.app "pair" [.pub "$B.1", .app "pair" [.pub "?tb.1", .app "pair" [.app "h" [.app "pair" [.pub "$B", .app "pair" [.pub "?tb", .app "pair" [.pub "?nb", .app "pair" [.pub "$A", .app "pair" [.fresh 17, .app "pair" [.pub "?xb", .app "aenc" [.pub "?m", .app "pk" [.fresh 6]]]]]]]]], .app "pair" [.pub "$B", .app "pair" [.fresh 28, .app "pair" [.pub "?xb.1", .app "aenc" [.fresh 39, .app "pk" [.fresh 2]]]]]]]]], .app "sign" [.app "h" [.app "pair" [.pub "$B.1", .app "pair" [.pub "?tb.1", .app "pair" [.app "h" [.app "pair" [.pub "$B", .app "pair" [.pub "?tb", .app "pair" [.pub "?nb", .app "pair" [.pub "$A", .app "pair" [.fresh 17, .app "pair" [.pub "?xb", .app "aenc" [.pub "?m", .app "pk" [.fresh 6]]]]]]]]], .app "pair" [.pub "$B", .app "pair" [.fresh 28, .app "pair" [.pub "?xb.1", .app "aenc" [.fresh 39, .app "pk" [.fresh 2]]]]]]]]], .fresh 23]]]]]]]]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"Ya", .fresh⟩, .fresh 30), (⟨"ltkA", .fresh⟩, .fresh 2), (⟨"ltkB", .fresh⟩, .fresh 23), (⟨"na", .fresh⟩, .fresh 28), (⟨"ta", .fresh⟩, .fresh 27), (⟨"xa", .fresh⟩, .fresh 29), (⟨"Yb", .msg⟩, .fresh 39), (⟨"nb", .msg⟩, .app "h" [.app "pair" [.pub "$B", .app "pair" [.pub "?tb", .app "pair" [.pub "?nb", .app "pair" [.pub "$A", .app "pair" [.fresh 17, .app "pair" [.pub "?xb", .app "aenc" [.pub "?m", .app "pk" [.fresh 6]]]]]]]]]), (⟨"tb", .msg⟩, .pub "?tb.1"), (⟨"xb", .msg⟩, .pub "?xb.1"), (⟨"A", .pub⟩, .pub "$B"), (⟨"B", .pub⟩, .pub "$B.1")]
def i12 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [26, 4, 32, 44])⟩
def s12 : ExecTrace := runStep transition s11 i12
def i13 : transition.Input := ⟨.isend, (.app "pair" [.pub "$B", .app "pair" [.pub "?tb", .app "pair" [.pub "?nb", .app "pair" [.pub "$A", .app "pair" [.fresh 17, .app "pair" [.pub "?xb", .app "pair" [.app "aenc" [.pub "?m", .app "pk" [.fresh 6]], .app "pair" [.app "h" [.app "pair" [.pub "$B", .app "pair" [.pub "?tb", .app "pair" [.pub "?nb", .app "pair" [.pub "$A", .app "pair" [.fresh 17, .app "pair" [.pub "?xb", .app "aenc" [.pub "?m", .app "pk" [.fresh 6]]]]]]]]], .app "sign" [.app "h" [.app "pair" [.pub "$B", .app "pair" [.pub "?tb", .app "pair" [.pub "?nb", .app "pair" [.pub "$A", .app "pair" [.fresh 17, .app "pair" [.pub "?xb", .app "aenc" [.pub "?m", .app "pk" [.fresh 6]]]]]]]]], .fresh 2]]]]]]]]] : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"Ya", .fresh⟩, .fresh 19), (⟨"ltkA", .fresh⟩, .fresh 6), (⟨"ltkB", .fresh⟩, .fresh 2), (⟨"na", .fresh⟩, .fresh 17), (⟨"ta", .fresh⟩, .fresh 16), (⟨"xa", .fresh⟩, .fresh 18), (⟨"Yb", .msg⟩, .pub "?m"), (⟨"nb", .msg⟩, .pub "?nb"), (⟨"tb", .msg⟩, .pub "?tb"), (⟨"xb", .msg⟩, .pub "?xb"), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i14 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [5, 8, 21, 48])⟩
def s14 : ExecTrace := runStep transition s13 i14

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?m") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig CcittX509_3.Register_pk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig CcittX509_3.Register_pk.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig CcittX509_3.Register_pk.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig CcittX509_3.Get_pk.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig CcittX509_3.A_send_1.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig CcittX509_3.Register_pk.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig CcittX509_3.A_send_1.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig CcittX509_3.Reveal_ltk.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig CcittX509_3.A_send_1.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "pair" [.pub "$B.1", .app "pair" [.pub "?tb.1", .app "pair" [.app "h" [.app "pair" [.pub "$B", .app "pair" [.pub "?tb", .app "pair" [.pub "?nb", .app "pair" [.pub "$A", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 22]]], .app "pair" [.pub "?xb", .app "aenc" [.pub "?m", .sent 15]]]]]]]], .app "pair" [.pub "$B", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 33]]], .app "pair" [.pub "?xb.1", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 42]]]]]], .app "pair" [.app "h" [.app "pair" [.pub "$B.1", .app "pair" [.pub "?tb.1", .app "pair" [.app "h" [.app "pair" [.pub "$B", .app "pair" [.pub "?tb", .app "pair" [.pub "?nb", .app "pair" [.pub "$A", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 22]]], .app "pair" [.pub "?xb", .app "aenc" [.pub "?m", .sent 15]]]]]]]], .app "pair" [.pub "$B", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 33]]], .app "pair" [.pub "?xb.1", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 42]]]]]]]]]]]]], .app "sign" [.app "h" [.app "pair" [.pub "$B.1", .app "pair" [.pub "?tb.1", .app "pair" [.app "h" [.app "pair" [.pub "$B", .app "pair" [.pub "?tb", .app "pair" [.pub "?nb", .app "pair" [.pub "$A", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 22]]], .app "pair" [.pub "?xb", .app "aenc" [.pub "?m", .sent 15]]]]]]]], .app "pair" [.pub "$B", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 33]]], .app "pair" [.pub "?xb.1", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 42]]]]]]]]]]]]], .sent 35]]]]]]]]]) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig CcittX509_3.A_send_2.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.app "pair" [.pub "$B", .app "pair" [.pub "?tb", .app "pair" [.pub "?nb", .app "pair" [.pub "$A", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 22]]], .app "pair" [.pub "?xb", .app "pair" [.app "aenc" [.pub "?m", .sent 15], .app "pair" [.app "h" [.app "pair" [.pub "$B", .app "pair" [.pub "?tb", .app "pair" [.pub "?nb", .app "pair" [.pub "$A", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 22]]], .app "pair" [.pub "?xb", .app "aenc" [.pub "?m", .sent 15]]]]]]]], .app "snd" [.app "snd" [.sent 46]]]]]]]]]]) _ (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig CcittX509_3.A_send_2.deep bs14 (by native_decide) (by native_decide))

theorem reachable : s14.Reachable transition := r14

theorem linear : Linear TamarinDyLean.DFact s14 := linear_of_nodup s14 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s14).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s14 CcittX509_3.Secrecy.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s14))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s14 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ CcittX509_3.Secrecy := fun h => TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide) (((semantics_iff CcittX509_3.Secrecy.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s14 reachable linear restrictions_hold)
end CcittX509_3.Replay
