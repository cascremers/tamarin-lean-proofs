import Distribution.examples.idbased.badIBSmodeling_BPIBS_4_simplified.Theory
import TamarinDyLean.Replay.Semantics

set_option tamarin.corpusLemmas true

#tamarin_dylean BP_IBS_BPIBS_4.deep as BP_IBS_BPIBS_4.AliveAttack
namespace BP_IBS_BPIBS_4.AliveAttack
open DY Tamarin
set_option maxRecDepth 8192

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
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 11), (⟨"A", .msg⟩, .pub "$B"), (⟨"Master_Auth_pk", .msg⟩, .app "pmult" [.fresh 0, .pub "Pauth"]), (⟨"Master_Sign_pk", .msg⟩, .app "pmult" [.fresh 4, .pub "Psign"]), (⟨"Sign_sk", .msg⟩, .app "pmult" [.fresh 4, .app "map" [.pub "$B"]])]
def i6 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [13])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "pair" [.pub "$B", .app "pair" [.app "pmult" [.pub "x", .pub "Pauth"], .app "pmult" [.app "mult" [.app "h" [.app "pair" [.pub "Responder", .app "pair" [.app "pmult" [.fresh 14, .pub "Pauth"], .app "pair" [.app "pmult" [.pub "x", .pub "Pauth"], .pub "$A"]]]], .fresh 4], .app "map" [.pub "$B"]]]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"a", .fresh⟩, .fresh 14), (⟨"id", .fresh⟩, .fresh 8), (⟨"Ini", .msg⟩, .pub "$A"), (⟨"Master_Auth_pk", .msg⟩, .app "pmult" [.fresh 0, .pub "Pauth"]), (⟨"Master_Sign_pk", .msg⟩, .app "pmult" [.fresh 4, .pub "Psign"]), (⟨"Resp", .msg⟩, .pub "$B"), (⟨"Sign_sk", .msg⟩, .app "pmult" [.fresh 4, .app "map" [.pub "$A"]]), (⟨"ini_share", .msg⟩, .app "pmult" [.fresh 14, .pub "Pauth"]), (⟨"resp_share", .msg⟩, .app "pmult" [.pub "x", .pub "Pauth"]), (⟨"signature", .msg⟩, .app "pmult" [.app "mult" [.app "h" [.app "pair" [.pub "Responder", .app "pair" [.app "pmult" [.fresh 14, .pub "Pauth"], .app "pair" [.app "pmult" [.pub "x", .pub "Pauth"], .pub "$A"]]]], .fresh 4], .app "map" [.pub "$B"]])]
def i8 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [16, 21])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig create_IB_AUTH_PrivateKeyGenerator.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig create_IB_SIGN_PrivateKeyGenerator.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig create_IB_identity.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig create_IB_identity.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Initiator_1send.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Reveal_IB_SIGN_privkey.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.pub "$B", .app "pair" [.app "pmult" [.pub "x", .pub "Pauth"], .app "pmult" [.app "h" [.app "pair" [.pub "Responder", .app "pair" [.app "fst" [.sent 17], .app "pair" [.app "pmult" [.pub "x", .pub "Pauth"], .pub "$A"]]]], .sent 19]]]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Initiator_2recv_send.deep bs8 (by native_decide) (by native_decide))

#tamarin_model_correspondence

theorem reachable : s8.Reachable transition := r8
theorem linear : Linear TamarinDyLean.DFact s8 := linear_of_nodup s8 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s8 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem alivenessInitiatorNoAuthReveal_refutation : ¬ alivenessInitiatorNoAuthReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s8) (by native_decide)
    (((semantics_iff alivenessInitiatorNoAuthReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s8 reachable linear restrictions_hold)

end BP_IBS_BPIBS_4.AliveAttack
