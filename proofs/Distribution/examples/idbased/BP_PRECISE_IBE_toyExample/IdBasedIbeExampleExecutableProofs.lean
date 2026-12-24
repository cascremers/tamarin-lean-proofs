import Distribution.examples.idbased.BP_PRECISE_IBE_toyExample.Theory
import TamarinDyLean.Replay.Semantics

set_option tamarin.corpusLemmas true

#tamarin_dylean BP_PRECISE_IBE_toyExample.deep as BP_PRECISE_IBE_toyExample.Replay
namespace BP_PRECISE_IBE_toyExample.Replay
open DY Tamarin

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
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"challenge", .fresh⟩, .fresh 10), (⟨"id", .fresh⟩, .fresh 4), (⟨"r", .fresh⟩, .fresh 11), (⟨"Master_pk", .msg⟩, .app "pmult" [.fresh 0, .pub "P"]), (⟨"User_sk", .msg⟩, .app "pmult" [.fresh 0, .app "h1" [.pub "Alice"]])]
def i4 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.app "pmult" [.fresh 11, .pub "P"], .app "xor" [.app "h2" [.app "exp" [.app "em" [.app "h1" [.pub "Bob"], .app "pmult" [.fresh 0, .pub "P"]], .fresh 11]], .app "pair" [.pub "Alice", .app "pair" [.pub "Bob", .fresh 10]]]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 7), (⟨"r", .fresh⟩, .fresh 17), (⟨"Master_pk", .msg⟩, .app "pmult" [.fresh 0, .pub "P"]), (⟨"U", .msg⟩, .app "pmult" [.fresh 11, .pub "P"]), (⟨"User_sk", .msg⟩, .app "pmult" [.fresh 0, .app "h1" [.pub "Bob"]]), (⟨"V", .msg⟩, .app "xor" [.app "h2" [.app "exp" [.app "em" [.app "h1" [.pub "Bob"], .app "pmult" [.fresh 0, .pub "P"]], .fresh 11]], .app "pair" [.pub "Alice", .app "pair" [.pub "Bob", .fresh 10]]])]
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [9, 16])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "pair" [.app "pmult" [.fresh 17, .pub "P"], .app "xor" [.app "h2" [.app "exp" [.app "em" [.app "h1" [.pub "Alice"], .app "pmult" [.fresh 0, .pub "P"]], .fresh 17]], .app "pair" [.app "snd" [.app "snd" [.app "xor" [.app "h2" [.app "em" [.app "pmult" [.fresh 0, .app "h1" [.pub "Bob"]], .app "pmult" [.fresh 11, .pub "P"]]], .app "xor" [.app "h2" [.app "exp" [.app "em" [.app "h1" [.pub "Bob"], .app "pmult" [.fresh 0, .pub "P"]], .fresh 11]], .app "pair" [.pub "Alice", .app "pair" [.pub "Bob", .fresh 10]]]]]], .pub "response"]]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"challenge", .fresh⟩, .fresh 10), (⟨"id", .fresh⟩, .fresh 4), (⟨"Master_pk", .msg⟩, .app "pmult" [.fresh 0, .pub "P"]), (⟨"U", .msg⟩, .app "pmult" [.fresh 17, .pub "P"]), (⟨"User_sk", .msg⟩, .app "pmult" [.fresh 0, .app "h1" [.pub "Alice"]]), (⟨"V", .msg⟩, .app "xor" [.app "h2" [.app "exp" [.app "em" [.app "h1" [.pub "Alice"], .app "pmult" [.fresh 0, .pub "P"]], .fresh 17]], .app "pair" [.app "snd" [.app "snd" [.app "xor" [.app "h2" [.app "em" [.app "pmult" [.fresh 0, .app "h1" [.pub "Bob"]], .app "pmult" [.fresh 11, .pub "P"]]], .app "xor" [.app "h2" [.app "exp" [.app "em" [.app "h1" [.pub "Bob"], .app "pmult" [.fresh 0, .pub "P"]], .fresh 11]], .app "pair" [.pub "Alice", .app "pair" [.pub "Bob", .fresh 10]]]]]], .pub "response"]])]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [13, 21])⟩
def s8 : ExecTrace := runStep transition s7 i8

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig create_IB_PrivateKeyGenerator.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig create_IB_identity.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig create_IB_identity.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Alice_send.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.sent 14) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Bob_recv.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.sent 19) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Alice_recv.deep bs8 (by native_decide) (by native_decide))

theorem reachable : s8.Reachable transition := r8

theorem linear : Linear TamarinDyLean.DFact s8 := linear_of_nodup s8 (by native_decide)

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s8 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem executability_lemma_proof : executability_lemma := by
  apply (semantics_iff executability_lemma.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s8, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s8) (by native_decide)⟩

end BP_PRECISE_IBE_toyExample.Replay
