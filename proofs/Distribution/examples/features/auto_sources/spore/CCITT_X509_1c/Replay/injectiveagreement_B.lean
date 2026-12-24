-- The replay of Tamarin's trace for lemma `injectiveagreement_B` of `examples/features/auto-sources/spore/CCITT_X509_1c.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.spore.CCITT_X509_1c.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.spore.CCITT_X509_1c.ReplayModel

set_option tamarin.corpusLemmas true

namespace CcittX509_1c.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 0), (⟨"X", .pub⟩, .pub "$X")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 4), (⟨"X", .pub⟩, .pub "$B")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"Ya", .fresh⟩, .fresh 11), (⟨"na", .fresh⟩, .fresh 9), (⟨"ta", .fresh⟩, .fresh 8), (⟨"xa", .fresh⟩, .fresh 10), (⟨"ltkA", .msg⟩, .fresh 0), (⟨"pkB", .msg⟩, .app "pk" [.fresh 4]), (⟨"A", .pub⟩, .pub "$X"), (⟨"B", .pub⟩, .pub "$B")]
def i3 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [7, 2])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "$X", .app "pair" [.fresh 8, .app "pair" [.fresh 9, .app "pair" [.pub "$B", .app "pair" [.fresh 10, .app "pair" [.app "aenc" [.app "pair" [.fresh 11, .app "pair" [.app "h" [.fresh 11], .app "sign" [.app "h" [.fresh 11], .fresh 0]]], .app "pk" [.fresh 4]], .app "pair" [.app "h" [.app "pair" [.fresh 8, .app "pair" [.fresh 9, .app "pair" [.pub "$B", .app "pair" [.fresh 10, .app "aenc" [.app "pair" [.fresh 11, .app "pair" [.app "h" [.fresh 11], .app "sign" [.app "h" [.fresh 11], .fresh 0]]], .app "pk" [.fresh 4]]]]]]], .app "sign" [.app "h" [.app "pair" [.fresh 8, .app "pair" [.fresh 9, .app "pair" [.pub "$B", .app "pair" [.fresh 10, .app "aenc" [.app "pair" [.fresh 11, .app "pair" [.app "h" [.fresh 11], .app "sign" [.app "h" [.fresh 11], .fresh 0]]], .app "pk" [.fresh 4]]]]]]], .fresh 0]]]]]]]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "$X", .app "pair" [.fresh 8, .app "pair" [.fresh 9, .app "pair" [.pub "$B", .app "pair" [.fresh 10, .app "pair" [.app "aenc" [.app "pair" [.fresh 11, .app "pair" [.app "h" [.fresh 11], .app "sign" [.app "h" [.fresh 11], .fresh 0]]], .app "pk" [.fresh 4]], .app "pair" [.app "h" [.app "pair" [.fresh 8, .app "pair" [.fresh 9, .app "pair" [.pub "$B", .app "pair" [.fresh 10, .app "aenc" [.app "pair" [.fresh 11, .app "pair" [.app "h" [.fresh 11], .app "sign" [.app "h" [.fresh 11], .fresh 0]]], .app "pk" [.fresh 4]]]]]]], .app "sign" [.app "h" [.app "pair" [.fresh 8, .app "pair" [.fresh 9, .app "pair" [.pub "$B", .app "pair" [.fresh 10, .app "aenc" [.app "pair" [.fresh 11, .app "pair" [.app "h" [.fresh 11], .app "sign" [.app "h" [.fresh 11], .fresh 0]]], .app "pk" [.fresh 4]]]]]]], .fresh 0]]]]]]]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ltkB", .fresh⟩, .fresh 4), (⟨"Ya", .msg⟩, .fresh 11), (⟨"na", .msg⟩, .fresh 9), (⟨"ta", .msg⟩, .fresh 8), (⟨"x", .msg⟩, .pub "$X"), (⟨"xa", .msg⟩, .fresh 10), (⟨"B", .pub⟩, .pub "$B")]
def i6 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [17, 3, 6])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ltkB", .fresh⟩, .fresh 4), (⟨"Ya", .msg⟩, .fresh 11), (⟨"na", .msg⟩, .fresh 9), (⟨"ta", .msg⟩, .fresh 8), (⟨"x", .msg⟩, .pub "$X"), (⟨"xa", .msg⟩, .fresh 10), (⟨"B", .pub⟩, .pub "$B")]
def i7 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [15, 3, 6])⟩
def s7 : ExecTrace := runStep transition s6 i7

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig CcittX509_1c.Register_pk.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig CcittX509_1c.Register_pk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig CcittX509_1c.A_send.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "$X", .app "pair" [.app "fst" [.app "snd" [.sent 13]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 13]]], .app "pair" [.pub "$B", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 13]]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 13]]]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 13]]]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 13]]]]]]]]]]]]]]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.pub "$X", .app "pair" [.app "fst" [.app "snd" [.sent 13]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 13]]], .app "pair" [.pub "$B", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 13]]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 13]]]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 13]]]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 13]]]]]]]]]]]]]]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig CcittX509_1c.B_receive.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig CcittX509_1c.B_receive.deep bs7 (by native_decide) (by native_decide))

theorem reachable : s7.Reachable transition := r7

theorem linear : Linear TamarinDyLean.DFact s7 := linear_of_nodup s7 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s7).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s7 CcittX509_1c.injectiveagreement_B.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s7))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s7 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ CcittX509_1c.injectiveagreement_B := fun h => TamarinDyLean.ev_false (actionAt_iff s7) (by native_decide) (((semantics_iff CcittX509_1c.injectiveagreement_B.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s7 reachable linear restrictions_hold)
end CcittX509_1c.Replay
