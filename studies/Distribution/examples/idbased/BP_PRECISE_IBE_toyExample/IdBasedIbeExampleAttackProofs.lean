import Distribution.examples.idbased.BP_PRECISE_IBE_toyExample.Theory
import TamarinDyLean.Replay.Semantics

set_option tamarin.corpusLemmas true

#tamarin_dylean BP_PRECISE_IBE_toyExample.deep as BP_PRECISE_IBE_toyExample.Attack
namespace BP_PRECISE_IBE_toyExample.Attack
open DY Tamarin
set_option maxRecDepth 8192

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"IBMasterPrivateKey", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"IBMasterPrivateKey", .fresh⟩, .fresh 0), (⟨"id", .fresh⟩, .fresh 4), (⟨"A", .pub⟩, .pub "Alice")]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"IBMasterPrivateKey", .fresh⟩, .fresh 0), (⟨"id", .fresh⟩, .fresh 7), (⟨"A", .pub⟩, .pub "Bob")]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 4), (⟨"A", .msg⟩, .pub "Alice"), (⟨"Master_pk", .msg⟩, .app "pmult" [.fresh 0, .pub "P"]), (⟨"User_sk", .msg⟩, .app "pmult" [.fresh 0, .app "h1" [.pub "Alice"]])]
def i4 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 7), (⟨"A", .msg⟩, .pub "Bob"), (⟨"Master_pk", .msg⟩, .app "pmult" [.fresh 0, .pub "P"]), (⟨"User_sk", .msg⟩, .app "pmult" [.fresh 0, .app "h1" [.pub "Bob"]])]
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"challenge", .fresh⟩, .fresh 14), (⟨"id", .fresh⟩, .fresh 4), (⟨"r", .fresh⟩, .fresh 15), (⟨"Master_pk", .msg⟩, .app "pmult" [.fresh 0, .pub "P"]), (⟨"User_sk", .msg⟩, .app "pmult" [.fresh 0, .app "h1" [.pub "Alice"]])]
def i6 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [6])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "pair" [.pub "P", .app "xor" [.app "h2" [.app "exp" [.app "em" [.app "h1" [.pub "Alice"], .pub "P"], .fresh 0]], .app "pair" [.fresh 14, .pub "response"]]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"challenge", .fresh⟩, .fresh 14), (⟨"id", .fresh⟩, .fresh 4), (⟨"Master_pk", .msg⟩, .app "pmult" [.fresh 0, .pub "P"]), (⟨"U", .msg⟩, .pub "P"), (⟨"User_sk", .msg⟩, .app "pmult" [.fresh 0, .app "h1" [.pub "Alice"]]), (⟨"V", .msg⟩, .app "xor" [.app "h2" [.app "exp" [.app "em" [.app "h1" [.pub "Alice"], .pub "P"], .fresh 0]], .app "pair" [.fresh 14, .pub "response"]])]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [17, 20])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig create_IB_PrivateKeyGenerator.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig create_IB_identity.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig create_IB_identity.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Reveal_IB_privkey.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Reveal_IB_privkey.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Alice_send.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.pub "P", .app "xor" [.app "h2" [.app "em" [.sent 11, .pub "P"]], .app "pair" [.app "snd" [.app "snd" [.app "xor" [.app "h2" [.app "em" [.sent 13, .app "fst" [.sent 18]]], .app "snd" [.sent 18]]]], .pub "response"]]]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Alice_recv.deep bs8 (by native_decide) (by native_decide))

#tamarin_model_correspondence

theorem reachable : s8.Reachable transition := r8
theorem linear : Linear TamarinDyLean.DFact s8 := linear_of_nodup s8 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s8 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem nonInjectiveAgreementChallenge_Initiator_ABcompro_refutation :
    ¬ nonInjectiveAgreementChallenge_Initiator_ABcompro := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s8) (by native_decide)
    (((semantics_iff nonInjectiveAgreementChallenge_Initiator_ABcompro.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s8 reachable linear restrictions_hold)

theorem nonInjectiveAgreementChallenge_Initiator_ABcompro_noInd_refutation :
    ¬ nonInjectiveAgreementChallenge_Initiator_ABcompro_noInd := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s8) (by native_decide)
    (((semantics_iff nonInjectiveAgreementChallenge_Initiator_ABcompro_noInd.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s8 reachable linear restrictions_hold)

end BP_PRECISE_IBE_toyExample.Attack
