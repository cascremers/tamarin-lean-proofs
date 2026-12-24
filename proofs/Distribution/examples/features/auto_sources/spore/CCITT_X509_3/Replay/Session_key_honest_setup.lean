-- The replay of Tamarin's trace for lemma `Session_key_honest_setup` of `examples/features/auto-sources/spore/CCITT_X509_3.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.spore.CCITT_X509_3.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.spore.CCITT_X509_3.ReplayModel

set_option tamarin.corpusLemmas true

namespace CcittX509_3.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 0), (⟨"X", .pub⟩, .pub "$B")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 4), (⟨"X", .pub⟩, .pub "$A")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"Ya", .fresh⟩, .fresh 11), (⟨"ltkA", .fresh⟩, .fresh 4), (⟨"ltkB", .fresh⟩, .fresh 0), (⟨"na", .fresh⟩, .fresh 9), (⟨"ta", .fresh⟩, .fresh 8), (⟨"xa", .fresh⟩, .fresh 10), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i3 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [3, 6])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .app "pair" [.fresh 8, .app "pair" [.fresh 9, .app "pair" [.pub "$B", .app "pair" [.fresh 10, .app "pair" [.app "aenc" [.fresh 11, .app "pk" [.fresh 0]], .app "pair" [.app "h" [.app "pair" [.fresh 8, .app "pair" [.fresh 9, .app "pair" [.pub "$B", .app "pair" [.fresh 10, .app "aenc" [.fresh 11, .app "pk" [.fresh 0]]]]]]], .app "sign" [.app "h" [.app "pair" [.fresh 8, .app "pair" [.fresh 9, .app "pair" [.pub "$B", .app "pair" [.fresh 10, .app "aenc" [.fresh 11, .app "pk" [.fresh 0]]]]]]], .fresh 4]]]]]]]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"Yb", .fresh⟩, .fresh 20), (⟨"ltkA", .fresh⟩, .fresh 4), (⟨"ltkB", .fresh⟩, .fresh 0), (⟨"nb", .fresh⟩, .fresh 18), (⟨"tb", .fresh⟩, .fresh 17), (⟨"xb", .fresh⟩, .fresh 19), (⟨"Ya", .msg⟩, .fresh 11), (⟨"na", .msg⟩, .fresh 9), (⟨"ta", .msg⟩, .fresh 8), (⟨"x", .msg⟩, .pub "$A"), (⟨"xa", .msg⟩, .fresh 10), (⟨"B", .pub⟩, .pub "$B")]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [16, 7, 2])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "pair" [.pub "$B", .app "pair" [.fresh 17, .app "pair" [.fresh 18, .app "pair" [.pub "$A", .app "pair" [.fresh 9, .app "pair" [.fresh 19, .app "pair" [.app "aenc" [.fresh 20, .app "pk" [.fresh 4]], .app "pair" [.app "h" [.app "pair" [.pub "$B", .app "pair" [.fresh 17, .app "pair" [.fresh 18, .app "pair" [.pub "$A", .app "pair" [.fresh 9, .app "pair" [.fresh 19, .app "aenc" [.fresh 20, .app "pk" [.fresh 4]]]]]]]]], .app "sign" [.app "h" [.app "pair" [.pub "$B", .app "pair" [.fresh 17, .app "pair" [.fresh 18, .app "pair" [.pub "$A", .app "pair" [.fresh 9, .app "pair" [.fresh 19, .app "aenc" [.fresh 20, .app "pk" [.fresh 4]]]]]]]]], .fresh 0]]]]]]]]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"Ya", .fresh⟩, .fresh 11), (⟨"ltkA", .fresh⟩, .fresh 4), (⟨"ltkB", .fresh⟩, .fresh 0), (⟨"na", .fresh⟩, .fresh 9), (⟨"ta", .fresh⟩, .fresh 8), (⟨"xa", .fresh⟩, .fresh 10), (⟨"Yb", .msg⟩, .fresh 20), (⟨"nb", .msg⟩, .fresh 18), (⟨"tb", .msg⟩, .fresh 17), (⟨"xb", .msg⟩, .fresh 19), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i7 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [3, 6, 13, 25])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .app "pair" [.fresh 18, .app "sign" [.fresh 18, .fresh 4]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"Yb", .fresh⟩, .fresh 20), (⟨"ltkA", .fresh⟩, .fresh 4), (⟨"ltkB", .fresh⟩, .fresh 0), (⟨"nb", .fresh⟩, .fresh 18), (⟨"tb", .fresh⟩, .fresh 17), (⟨"xb", .fresh⟩, .fresh 19), (⟨"Ya", .msg⟩, .fresh 11), (⟨"na", .msg⟩, .fresh 9), (⟨"ta", .msg⟩, .fresh 8), (⟨"x", .msg⟩, .pub "$A"), (⟨"xa", .msg⟩, .fresh 10), (⟨"B", .pub⟩, .pub "$B")]
def i9 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [29, 7, 2, 22])⟩
def s9 : ExecTrace := runStep transition s8 i9

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig CcittX509_3.Register_pk.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig CcittX509_3.Register_pk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig CcittX509_3.A_send_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "$A", .app "pair" [.app "fst" [.app "snd" [.sent 14]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 14]]], .app "pair" [.pub "$B", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 14]]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 14]]]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 14]]]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 14]]]]]]]]]]]]]]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig CcittX509_3.B_receive_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.pub "$B", .app "pair" [.app "fst" [.app "snd" [.sent 23]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 23]]], .app "pair" [.pub "$A", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 14]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 23]]]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 23]]]]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 23]]]]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 23]]]]]]]]]]]]]]]]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig CcittX509_3.A_send_2.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.pub "$A", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 23]]], .app "snd" [.app "snd" [.sent 27]]]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig CcittX509_3.B_receive_2.deep bs9 (by native_decide) (by native_decide))

theorem reachable : s9.Reachable transition := r9

theorem linear : Linear TamarinDyLean.DFact s9 := linear_of_nodup s9 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s9).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s9 CcittX509_3.Session_key_honest_setup.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s9))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s9 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : CcittX509_3.Session_key_honest_setup := (semantics_iff CcittX509_3.Session_key_honest_setup.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s9, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s9) (by native_decide)⟩
end CcittX509_3.Replay
