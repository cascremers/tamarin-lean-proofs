-- The replay of Tamarin's trace for lemma `nonInjectiveAgreementChallenge_Initiator_ABcompro` of `examples/idbased/BP_ABSTRACT_IBE_toyExample.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.idbased.BP_ABSTRACT_IBE_toyExample.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.idbased.BP_ABSTRACT_IBE_toyExample.ReplayModel

set_option tamarin.corpusLemmas true

namespace BP_ABSTRACT_IBE_toyExample.Replay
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
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 11), (⟨"A", .msg⟩, .pub "Bob"), (⟨"Master_pk", .msg⟩, .app "GetIBMasterPublicKey" [.fresh 0]), (⟨"User_sk", .msg⟩, .app "IBPriv" [.pub "Bob", .fresh 0])]
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [13])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "idenc" [.app "pair" [.fresh 7, .pub "response"], .app "IBPub" [.pub "Alice", .app "GetIBMasterPublicKey" [.fresh 0]]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"challenge", .fresh⟩, .fresh 7), (⟨"id", .fresh⟩, .fresh 4), (⟨"Master_pk", .msg⟩, .app "GetIBMasterPublicKey" [.fresh 0]), (⟨"User_sk", .msg⟩, .app "IBPriv" [.pub "Alice", .fresh 0]), (⟨"mIn", .msg⟩, .app "idenc" [.app "pair" [.fresh 7, .pub "response"], .app "IBPub" [.pub "Alice", .app "GetIBMasterPublicKey" [.fresh 0]]])]
def i7 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [9, 17])⟩
def s7 : ExecTrace := runStep transition s6 i7

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig BP_ABSTRACT_IBE_toyExample.create_IB_PrivateKeyGenerator.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig BP_ABSTRACT_IBE_toyExample.create_IB_identity.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig BP_ABSTRACT_IBE_toyExample.Alice_send.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig BP_ABSTRACT_IBE_toyExample.create_IB_identity.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig BP_ABSTRACT_IBE_toyExample.Reveal_IB_privkey.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "idenc" [.app "pair" [.app "snd" [.app "snd" [.app "iddec" [.sent 10, .sent 15]]], .pub "response"], .app "IBPub" [.pub "Alice", .app "snd" [.sent 3]]]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig BP_ABSTRACT_IBE_toyExample.Alice_recv.deep bs7 (by native_decide) (by native_decide))

theorem reachable : s7.Reachable transition := r7

theorem linear : Linear TamarinDyLean.DFact s7 := linear_of_nodup s7 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s7).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s7 BP_ABSTRACT_IBE_toyExample.nonInjectiveAgreementChallenge_Initiator_ABcompro.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s7))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s7 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ BP_ABSTRACT_IBE_toyExample.nonInjectiveAgreementChallenge_Initiator_ABcompro := fun h => TamarinDyLean.ev_false (actionAt_iff s7) (by native_decide) (((semantics_iff BP_ABSTRACT_IBE_toyExample.nonInjectiveAgreementChallenge_Initiator_ABcompro.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s7 reachable linear restrictions_hold)
end BP_ABSTRACT_IBE_toyExample.Replay
