-- The replay of Tamarin's trace for lemma `executability_lemma` of `examples/idbased/BP_ABSTRACT_IBS_toyExample.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.idbased.BP_ABSTRACT_IBS_toyExample.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.idbased.BP_ABSTRACT_IBS_toyExample.ReplayModel

set_option tamarin.corpusLemmas true

namespace BP_ABSTRACT_IBS_toyExample.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"IBMasterPrivateKey", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 4), (⟨"IBMasterPrivateKey", .msg⟩, .fresh 0), (⟨"A", .pub⟩, .pub "Alice")]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"challenge", .fresh⟩, .fresh 7), (⟨"id", .fresh⟩, .fresh 4), (⟨"Master_pk", .msg⟩, .app "GetIBMasterPublicKey" [.fresh 0]), (⟨"User_sk", .msg⟩, .app "IBPriv" [.pub "Alice", .fresh 0])]
def i3 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [6])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 11), (⟨"IBMasterPrivateKey", .msg⟩, .fresh 0), (⟨"A", .pub⟩, .pub "Bob")]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [2])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.app "idsign" [.app "pair" [.pub "Alice", .app "pair" [.pub "Bob", .fresh 7]], .app "IBPriv" [.pub "Alice", .fresh 0]], .app "pair" [.pub "Alice", .app "pair" [.pub "Bob", .fresh 7]]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 11), (⟨"Master_pk", .msg⟩, .app "GetIBMasterPublicKey" [.fresh 0]), (⟨"User_sk", .msg⟩, .app "IBPriv" [.pub "Bob", .fresh 0]), (⟨"challenge", .msg⟩, .fresh 7), (⟨"s", .msg⟩, .app "idsign" [.app "pair" [.pub "Alice", .app "pair" [.pub "Bob", .fresh 7]], .app "IBPriv" [.pub "Alice", .fresh 0]])]
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [13, 15])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "pair" [.app "idsign" [.fresh 7, .app "IBPriv" [.pub "Bob", .fresh 0]], .fresh 7] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"challenge", .fresh⟩, .fresh 7), (⟨"id", .fresh⟩, .fresh 4), (⟨"Master_pk", .msg⟩, .app "GetIBMasterPublicKey" [.fresh 0]), (⟨"User_sk", .msg⟩, .app "IBPriv" [.pub "Alice", .fresh 0]), (⟨"s", .msg⟩, .app "idsign" [.fresh 7, .app "IBPriv" [.pub "Bob", .fresh 0]])]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [9, 19])⟩
def s8 : ExecTrace := runStep transition s7 i8

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig BP_ABSTRACT_IBS_toyExample.create_IB_PrivateKeyGenerator.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig BP_ABSTRACT_IBS_toyExample.create_IB_identity.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig BP_ABSTRACT_IBS_toyExample.Alice_send.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig BP_ABSTRACT_IBS_toyExample.create_IB_identity.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.app "fst" [.sent 10], .app "pair" [.pub "Alice", .app "pair" [.pub "Bob", .app "snd" [.app "snd" [.app "snd" [.sent 10]]]]]]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig BP_ABSTRACT_IBS_toyExample.Bob_recv.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.app "fst" [.sent 17], .app "snd" [.app "snd" [.app "snd" [.sent 10]]]]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig BP_ABSTRACT_IBS_toyExample.Alice_recv.deep bs8 (by native_decide) (by native_decide))

theorem reachable : s8.Reachable transition := r8

theorem linear : Linear TamarinDyLean.DFact s8 := linear_of_nodup s8 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s8).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s8 BP_ABSTRACT_IBS_toyExample.executability_lemma.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s8))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s8 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : BP_ABSTRACT_IBS_toyExample.executability_lemma := (semantics_iff BP_ABSTRACT_IBS_toyExample.executability_lemma.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s8, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s8) (by native_decide)⟩
end BP_ABSTRACT_IBS_toyExample.Replay
