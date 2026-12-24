-- The replay of Tamarin's trace for lemma `nonInjectiveAgreementChallenge_Responder_BAcompro` of `examples/idbased/BP_ABSTRACT_IBS_toyExample.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.idbased.BP_ABSTRACT_IBS_toyExample.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.idbased.BP_ABSTRACT_IBS_toyExample.ReplayModel

set_option tamarin.corpusLemmas true

namespace BP_ABSTRACT_IBS_toyExample.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"IBMasterPrivateKey", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 4), (⟨"IBMasterPrivateKey", .msg⟩, .fresh 0), (⟨"A", .pub⟩, .pub "Bob")]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 7), (⟨"IBMasterPrivateKey", .msg⟩, .fresh 0), (⟨"A", .pub⟩, .pub "Alice")]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 7), (⟨"A", .msg⟩, .pub "Alice"), (⟨"Master_pk", .msg⟩, .app "GetIBMasterPublicKey" [.fresh 0]), (⟨"User_sk", .msg⟩, .app "IBPriv" [.pub "Alice", .fresh 0])]
def i4 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [9])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.app "idsign" [.app "pair" [.pub "Alice", .app "pair" [.pub "Bob", .pub "?t"]], .app "IBPriv" [.pub "Alice", .fresh 0]], .app "pair" [.pub "Alice", .app "pair" [.pub "Bob", .pub "?t"]]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 4), (⟨"Master_pk", .msg⟩, .app "GetIBMasterPublicKey" [.fresh 0]), (⟨"User_sk", .msg⟩, .app "IBPriv" [.pub "Bob", .fresh 0]), (⟨"challenge", .msg⟩, .pub "?t"), (⟨"s", .msg⟩, .app "idsign" [.app "pair" [.pub "Alice", .app "pair" [.pub "Bob", .pub "?t"]], .app "IBPriv" [.pub "Alice", .fresh 0]])]
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [6, 13])⟩
def s6 : ExecTrace := runStep transition s5 i6

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig BP_ABSTRACT_IBS_toyExample.create_IB_PrivateKeyGenerator.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig BP_ABSTRACT_IBS_toyExample.create_IB_identity.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig BP_ABSTRACT_IBS_toyExample.create_IB_identity.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig BP_ABSTRACT_IBS_toyExample.Reveal_IB_privkey.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.app "idsign" [.app "pair" [.pub "Alice", .app "pair" [.pub "Bob", .pub "?t"]], .sent 11], .app "pair" [.pub "Alice", .app "pair" [.pub "Bob", .pub "?t"]]]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig BP_ABSTRACT_IBS_toyExample.Bob_recv.deep bs6 (by native_decide) (by native_decide))

theorem reachable : s6.Reachable transition := r6

theorem linear : Linear TamarinDyLean.DFact s6 := linear_of_nodup s6 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s6).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s6 BP_ABSTRACT_IBS_toyExample.nonInjectiveAgreementChallenge_Responder_BAcompro.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s6))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s6 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ BP_ABSTRACT_IBS_toyExample.nonInjectiveAgreementChallenge_Responder_BAcompro := fun h => TamarinDyLean.ev_false (actionAt_iff s6) (by native_decide) (((semantics_iff BP_ABSTRACT_IBS_toyExample.nonInjectiveAgreementChallenge_Responder_BAcompro.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s6 reachable linear restrictions_hold)
end BP_ABSTRACT_IBS_toyExample.Replay
