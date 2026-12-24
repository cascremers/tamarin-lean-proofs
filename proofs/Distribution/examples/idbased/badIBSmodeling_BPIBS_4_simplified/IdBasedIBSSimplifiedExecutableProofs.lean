import Distribution.examples.idbased.badIBSmodeling_BPIBS_4_simplified.Theory
import TamarinDyLean.Replay.Semantics

set_option tamarin.corpusLemmas true

#tamarin_dylean BP_IBS_BPIBS_4.deep as BP_IBS_BPIBS_4.Replay
namespace BP_IBS_BPIBS_4.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"IBMasterPrivateKey", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"IBMasterPrivateKey", .fresh⟩, .fresh 4)]
def i2 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 8), (⟨"Auth_IBMasterPrivateKey", .msg⟩, .fresh 0), (⟨"Sign_IBMasterPrivateKey", .msg⟩, .fresh 4), (⟨"A", .pub⟩, .pub "$A")]
def i3 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2, 6])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 11), (⟨"Auth_IBMasterPrivateKey", .msg⟩, .fresh 0), (⟨"Sign_IBMasterPrivateKey", .msg⟩, .fresh 4), (⟨"A", .pub⟩, .pub "$B")]
def i4 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [2, 6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"a", .fresh⟩, .fresh 14), (⟨"id", .fresh⟩, .fresh 8), (⟨"Ini", .msg⟩, .pub "$A"), (⟨"Master_Auth_pk", .msg⟩, .app "pmult" [.fresh 0, .pub "Pauth"]), (⟨"Master_Sign_pk", .msg⟩, .app "pmult" [.fresh 4, .pub "Psign"]), (⟨"Sign_sk", .msg⟩, .app "pmult" [.fresh 4, .app "map" [.pub "$A"]])]
def i5 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [10])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "pair" [.app "pmult" [.fresh 14, .pub "Pauth"], .pub "$A"] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"b", .fresh⟩, .fresh 20), (⟨"id", .fresh⟩, .fresh 11), (⟨"Ini", .msg⟩, .pub "$A"), (⟨"Master_Auth_pk", .msg⟩, .app "pmult" [.fresh 0, .pub "Pauth"]), (⟨"Master_Sign_pk", .msg⟩, .app "pmult" [.fresh 4, .pub "Psign"]), (⟨"Resp", .msg⟩, .pub "$B"), (⟨"Sign_sk", .msg⟩, .app "pmult" [.fresh 4, .app "map" [.pub "$B"]]), (⟨"ini_share", .msg⟩, .app "pmult" [.fresh 14, .pub "Pauth"])]
def i7 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [13, 19])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.pub "$B", .app "pair" [.app "pmult" [.fresh 20, .pub "Pauth"], .app "pmult" [.app "h" [.app "pair" [.pub "Responder", .app "pair" [.app "pmult" [.fresh 14, .pub "Pauth"], .app "pair" [.app "pmult" [.fresh 20, .pub "Pauth"], .pub "$A"]]]], .app "pmult" [.fresh 4, .app "map" [.pub "$B"]]]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"a", .fresh⟩, .fresh 14), (⟨"id", .fresh⟩, .fresh 8), (⟨"Ini", .msg⟩, .pub "$A"), (⟨"Master_Auth_pk", .msg⟩, .app "pmult" [.fresh 0, .pub "Pauth"]), (⟨"Master_Sign_pk", .msg⟩, .app "pmult" [.fresh 4, .pub "Psign"]), (⟨"Resp", .msg⟩, .pub "$B"), (⟨"Sign_sk", .msg⟩, .app "pmult" [.fresh 4, .app "map" [.pub "$A"]]), (⟨"ini_share", .msg⟩, .app "pmult" [.fresh 14, .pub "Pauth"]), (⟨"resp_share", .msg⟩, .app "pmult" [.fresh 20, .pub "Pauth"]), (⟨"signature", .msg⟩, .app "pmult" [.app "h" [.app "pair" [.pub "Responder", .app "pair" [.app "pmult" [.fresh 14, .pub "Pauth"], .app "pair" [.app "pmult" [.fresh 20, .pub "Pauth"], .pub "$A"]]]], .app "pmult" [.fresh 4, .app "map" [.pub "$B"]]])]
def i9 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [16, 25])⟩
def s9 : ExecTrace := runStep transition s8 i9

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig create_IB_AUTH_PrivateKeyGenerator.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig create_IB_SIGN_PrivateKeyGenerator.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig create_IB_identity.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig create_IB_identity.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Initiator_1send.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.sent 17) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Responder_1recv_send.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.sent 23) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Initiator_2recv_send.deep bs9 (by native_decide) (by native_decide))

theorem reachable : s9.Reachable transition := r9

theorem linear : Linear TamarinDyLean.DFact s9 := linear_of_nodup s9 (by native_decide)

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s9 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem executability_lemma_proof : executability_lemma := by
  apply (semantics_iff executability_lemma.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s9, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s9) (by native_decide)⟩

end BP_IBS_BPIBS_4.Replay
