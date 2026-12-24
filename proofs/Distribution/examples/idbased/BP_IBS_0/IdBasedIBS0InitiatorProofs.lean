import Distribution.examples.idbased.BP_IBS_0.Theory
import TamarinDyLean.Replay.Semantics

/- Two prefixes of one graph recovered by spthy2lean explore from the stored
   initiator proofs of idbased/proofs/BP_IBS_0_full-without-secrecy.spthy.
   Check the restrictions and each conclusion on the original IBS 0 theory. -/
set_option tamarin.corpusLemmas true

#tamarin_dylean BP_IBS_0.deep as BP_IBS_0.Initiator
namespace BP_IBS_0.Initiator
open DY Tamarin
set_option maxRecDepth 8192
def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"IBMasterPrivateKey", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"IBMasterPrivateKey", .fresh⟩, .fresh 4)]
def i2 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 8), (⟨"Auth_IBMasterPrivateKey", .msg⟩, .fresh 0), (⟨"Sign_IBMasterPrivateKey", .msg⟩, .fresh 4), (⟨"A", .pub⟩, .pub "$A")]
def i3 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2, 6])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"a", .fresh⟩, .fresh 11), (⟨"id", .fresh⟩, .fresh 8), (⟨"Auth_pk", .msg⟩, .app "pmult" [.fresh 0, .pub "P"]), (⟨"Auth_sk", .msg⟩, .app "IBPriv" [.pub "$A", .fresh 0]), (⟨"Ini", .msg⟩, .pub "$A"), (⟨"Sign_pk", .msg⟩, .app "GetIBMasterPublicKey" [.fresh 4]), (⟨"Sign_sk", .msg⟩, .app "IBPriv" [.pub "$A", .fresh 4])]
def i4 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [10])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 15), (⟨"Auth_IBMasterPrivateKey", .msg⟩, .fresh 0), (⟨"Sign_IBMasterPrivateKey", .msg⟩, .fresh 4), (⟨"A", .pub⟩, .pub "$A.3")]
def i5 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [2, 6])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 15), (⟨"A", .msg⟩, .pub "$A.3"), (⟨"Auth_pk", .msg⟩, .app "pmult" [.fresh 0, .pub "P"]), (⟨"Auth_sk", .msg⟩, .app "IBPriv" [.pub "$A.3", .fresh 0]), (⟨"Sign_pk", .msg⟩, .app "GetIBMasterPublicKey" [.fresh 4]), (⟨"Sign_sk", .msg⟩, .app "IBPriv" [.pub "$A.3", .fresh 4])]
def i6 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [17])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 20), (⟨"Auth_IBMasterPrivateKey", .msg⟩, .fresh 0), (⟨"Sign_IBMasterPrivateKey", .msg⟩, .fresh 4), (⟨"A", .pub⟩, .pub "$A.1")]
def i7 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [2, 6])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"a", .fresh⟩, .fresh 23), (⟨"id", .fresh⟩, .fresh 20), (⟨"Auth_pk", .msg⟩, .app "pmult" [.fresh 0, .pub "P"]), (⟨"Auth_sk", .msg⟩, .app "IBPriv" [.pub "$A.1", .fresh 0]), (⟨"Ini", .msg⟩, .pub "$A.1"), (⟨"Sign_pk", .msg⟩, .app "GetIBMasterPublicKey" [.fresh 4]), (⟨"Sign_sk", .msg⟩, .app "IBPriv" [.pub "$A.1", .fresh 4])]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [22])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 27), (⟨"Auth_IBMasterPrivateKey", .msg⟩, .fresh 0), (⟨"Sign_IBMasterPrivateKey", .msg⟩, .fresh 4), (⟨"A", .pub⟩, .pub "$A.2")]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [2, 6])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"a", .fresh⟩, .fresh 30), (⟨"id", .fresh⟩, .fresh 27), (⟨"Auth_pk", .msg⟩, .app "pmult" [.fresh 0, .pub "P"]), (⟨"Auth_sk", .msg⟩, .app "IBPriv" [.pub "$A.2", .fresh 0]), (⟨"Ini", .msg⟩, .pub "$A.2"), (⟨"Sign_pk", .msg⟩, .app "GetIBMasterPublicKey" [.fresh 4]), (⟨"Sign_sk", .msg⟩, .app "IBPriv" [.pub "$A.2", .fresh 4])]
def i10 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [29])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A.3", .app "pair" [.app "pair" [.app "pmult" [.fresh 23, .pub "P"], .app "pair" [.app "pmult" [.fresh 11, .pub "P"], .pub "?resp_share"]], .app "idsign" [.app "pair" [.app "pmult" [.fresh 30, .pub "P"], .app "pair" [.app "pmult" [.fresh 23, .pub "P"], .app "pair" [.app "pmult" [.fresh 11, .pub "P"], .pub "?resp_share"]]], .app "IBPriv" [.pub "$A.3", .fresh 4]]]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"a", .fresh⟩, .fresh 30), (⟨"id", .fresh⟩, .fresh 27), (⟨"Auth_pk", .msg⟩, .app "pmult" [.fresh 0, .pub "P"]), (⟨"Auth_sk", .msg⟩, .app "IBPriv" [.pub "$A.2", .fresh 0]), (⟨"Ini", .msg⟩, .pub "$A.2"), (⟨"Resp", .msg⟩, .pub "$A.3"), (⟨"Sign_pk", .msg⟩, .app "GetIBMasterPublicKey" [.fresh 4]), (⟨"Sign_sk", .msg⟩, .app "IBPriv" [.pub "$A.2", .fresh 4]), (⟨"ini_share", .msg⟩, .app "pmult" [.fresh 30, .pub "P"]), (⟨"resp_share", .msg⟩, .app "pair" [.app "pmult" [.fresh 23, .pub "P"], .app "pair" [.app "pmult" [.fresh 11, .pub "P"], .pub "?resp_share"]]), (⟨"signature", .msg⟩, .app "idsign" [.app "pair" [.app "pmult" [.fresh 30, .pub "P"], .app "pair" [.app "pmult" [.fresh 23, .pub "P"], .app "pair" [.app "pmult" [.fresh 11, .pub "P"], .pub "?resp_share"]]], .app "IBPriv" [.pub "$A.3", .fresh 4]])]
def i12 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [32, 35])⟩
def s12 : ExecTrace := runStep transition s11 i12
def i13 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A.2", .app "pair" [.app "pair" [.app "pmult" [.fresh 11, .pub "P"], .pub "?resp_share"], .app "idsign" [.app "pair" [.app "pmult" [.fresh 23, .pub "P"], .app "pair" [.app "pmult" [.fresh 11, .pub "P"], .pub "?resp_share"]], .app "IBPriv" [.pub "$A.2", .fresh 4]]]] : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"a", .fresh⟩, .fresh 23), (⟨"id", .fresh⟩, .fresh 20), (⟨"Auth_pk", .msg⟩, .app "pmult" [.fresh 0, .pub "P"]), (⟨"Auth_sk", .msg⟩, .app "IBPriv" [.pub "$A.1", .fresh 0]), (⟨"Ini", .msg⟩, .pub "$A.1"), (⟨"Resp", .msg⟩, .pub "$A.2"), (⟨"Sign_pk", .msg⟩, .app "GetIBMasterPublicKey" [.fresh 4]), (⟨"Sign_sk", .msg⟩, .app "IBPriv" [.pub "$A.1", .fresh 4]), (⟨"ini_share", .msg⟩, .app "pmult" [.fresh 23, .pub "P"]), (⟨"resp_share", .msg⟩, .app "pair" [.app "pmult" [.fresh 11, .pub "P"], .pub "?resp_share"]), (⟨"signature", .msg⟩, .app "idsign" [.app "pair" [.app "pmult" [.fresh 23, .pub "P"], .app "pair" [.app "pmult" [.fresh 11, .pub "P"], .pub "?resp_share"]], .app "IBPriv" [.pub "$A.2", .fresh 4]])]
def i14 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [25, 39])⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig BP_IBS_0.create_IB_AUTH_PrivateKeyGenerator.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig BP_IBS_0.create_IB_SIGN_PrivateKeyGenerator.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig BP_IBS_0.create_IB_identity.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig BP_IBS_0.Initiator_1send.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig BP_IBS_0.create_IB_identity.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig BP_IBS_0.Reveal_IB_SIGN_privkey.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig BP_IBS_0.create_IB_identity.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig BP_IBS_0.Initiator_1send.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig BP_IBS_0.create_IB_identity.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig BP_IBS_0.Initiator_1send.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "pair" [.pub "$A.3", .app "pair" [.app "pair" [.app "fst" [.sent 26], .app "pair" [.app "fst" [.sent 14], .pub "?resp_share"]], .app "idsign" [.app "pair" [.app "fst" [.sent 33], .app "pair" [.app "fst" [.sent 26], .app "pair" [.app "fst" [.sent 14], .pub "?resp_share"]]], .sent 19]]]) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig BP_IBS_0.Initiator_2recv_send.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.app "pair" [.pub "$A.2", .app "pair" [.app "pair" [.app "fst" [.sent 14], .pub "?resp_share"], .sent 37]]) _ (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig BP_IBS_0.Initiator_2recv_send.deep bs14 (by native_decide) (by native_decide))
#tamarin_model_correspondence
namespace At12
theorem reachable : s12.Reachable transition := r12
theorem linear : Linear TamarinDyLean.DFact s12 := linear_of_nodup s12 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s12 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem alivenessInitiatorNoAuthReveal_refutation : ¬ alivenessInitiatorNoAuthReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s12) (by native_decide)
    (((semantics_iff BP_IBS_0.alivenessInitiatorNoAuthReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s12 reachable linear restrictions_hold)
end At12
namespace At14
theorem reachable : s14.Reachable transition := r14
theorem linear : Linear TamarinDyLean.DFact s14 := linear_of_nodup s14 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s14 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem alivenessInitiatorNoSignReveal_refutation : ¬ alivenessInitiatorNoSignReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_0.alivenessInitiatorNoSignReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)

theorem weakagreementInitiatorNoSignReveal_refutation : ¬ weakagreementInitiatorNoSignReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_0.weakagreementInitiatorNoSignReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)

theorem noninjectiveagreemenInitiatorNoSignReveal_refutation : ¬ noninjectiveagreemenInitiatorNoSignReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_0.noninjectiveagreemenInitiatorNoSignReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)

theorem injectiveagreementInitiatorNoSignReveal_refutation : ¬ injectiveagreementInitiatorNoSignReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_0.injectiveagreementInitiatorNoSignReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)
end At14
end BP_IBS_0.Initiator
