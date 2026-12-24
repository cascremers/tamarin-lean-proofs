import Distribution.examples.experiments.DJB.Theory
import TamarinDyLean.Replay.Semantics

set_option tamarin.corpusLemmas true

#tamarin_dylean DJB.deep as DJB.Replay
namespace DJB.Replay
open DY Tamarin
set_option maxRecDepth 8192

private def pkI : GTerm := .app "exp" [.pub "g", .fresh 0]
private def pkR : GTerm := .app "exp" [.pub "g", .fresh 5]
private def epkI : GTerm := .app "exp" [.pub "g", .fresh 10]
private def epkR : GTerm := .app "exp" [.pub "g", .fresh 16]
private def keyScp : GTerm := .app "h" [.app "exp" [pkI, .fresh 10]]
private def keySc : GTerm := .app "h" [.app "exp" [pkI, .fresh 5]]
private def keySpcp : GTerm := .app "h" [.app "exp" [epkR, .fresh 10]]
private def yResp1 : GTerm :=
  .app "exp" [.pub "g", .app "mult" [.fresh 0, .app "mult" [.fresh 10, .app "inv" [.fresh 5]]]]

def s0 : ExecTrace := Trace.empty

-- Step 1: Register_pk($I, ~ltkI = .fresh 0) -> !Ltk at 2, !Pk at 3, Out(pkI) at 4
def bs1 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltk", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$I")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1

-- Step 2: Register_pk($R, ~ltkR = .fresh 5) -> !Ltk at 7, !Pk at 8, Out(pkR) at 9
def bs2 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ltk", .fresh⟩, .fresh 5), (⟨"A", .pub⟩, .pub "$R")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2

-- Step 3: Init_1 with $R acting as initiator toward $I (~ekI = .fresh 10) -> Init_1 at 12, Out at 13
def bs3 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ekI", .fresh⟩, .fresh 10), (⟨"ltkI", .fresh⟩, .fresh 5),
   (⟨"pkR", .msg⟩, pkI), (⟨"I", .pub⟩, .pub "$R"), (⟨"R", .pub⟩, .pub "$I")]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [7, 3])⟩
def s3 : ExecTrace := runStep transition s2 i3

-- Step 4: Deliver <$I, $R, epkI, senc('0', keyScp)> to Resp_1 -> In at 15
def msg4 : GTerm :=
  .app "pair" [.pub "$I", .app "pair" [.pub "$R", .app "pair" [epkI, .app "senc" [.pub "0", keyScp]]]]
def i4 : transition.Input := ⟨.isend, msg4.eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4

-- Step 5: Resp_1 for ($I, $R) with unbound Y = g^(~ltkI * ~ekI * inv(~ltkR)) so h(Y^~ltkR) = keyScp
-- Allocates ~ekR = .fresh 16, ~cookie = .fresh 17 -> Resp_1 at 19, Out at 20
def bs5 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ekR", .fresh⟩, .fresh 16), (⟨"cookie", .fresh⟩, .fresh 17), (⟨"ltkR", .fresh⟩, .fresh 5),
   (⟨"X", .msg⟩, epkI), (⟨"Y", .msg⟩, yResp1), (⟨"pkI", .msg⟩, pkI),
   (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [7, 3, 15])⟩
def s5 : ExecTrace := runStep transition s4 i5

-- Step 6: Reflect Resp_1's encrypted reply back to $R's Init_2 (re-labeled <$I, $R, ...>) -> In at 22
def msg6 : GTerm :=
  .app "pair" [.pub "$I", .app "pair" [.pub "$R",
    .app "senc" [.app "pair" [epkR, .fresh 17], keyScp]]]
def i6 : transition.Input := ⟨.isend, msg6.eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6

-- Step 7: $R finishes Init_2 as initiator toward $I -> AcceptedI(~ekI, $R, $I, epkI, epkR, keySpcp) at 23,
-- !SessionKey at 24, Out at 25 (containing ~cookie and senc(<pkR, senc(epkI, keySc)>, keySpcp))
def bs7 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ekI", .fresh⟩, .fresh 10), (⟨"ltkI", .fresh⟩, .fresh 5),
   (⟨"Y", .msg⟩, epkR), (⟨"cookie", .msg⟩, .fresh 17), (⟨"pkR", .msg⟩, pkI),
   (⟨"I", .pub⟩, .pub "$R"), (⟨"R", .pub⟩, .pub "$I")]
def i7 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [12, 22])⟩
def s7 : ExecTrace := runStep transition s6 i7

-- Step 8: Sessionkey_Reveal on $R's initiator session ~ekI (not a partner of AcceptedR($I, $R, ...)) -> Out(keySpcp) at 27
def bs8 : TamarinDyLean.Replay.Bindings :=
  [(⟨"tid", .fresh⟩, .fresh 10), (⟨"k", .msg⟩, keySpcp),
   (⟨"I", .pub⟩, .pub "$R"), (⟨"R", .pub⟩, .pub "$I")]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [24])⟩
def s8 : ExecTrace := runStep transition s7 i8

-- Step 9: Observe K(keySpcp) at 28
def i9 : transition.Input := ⟨.isend, keySpcp.eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9

-- Step 10: Decrypt senc(epkI, keySc) using keySpcp, re-wrap with pkI under keySpcp, deliver to Resp_2 -> In at 31
def msg10 : GTerm :=
  .app "pair" [.pub "$I", .app "pair" [.pub "$R", .app "pair" [epkI, .app "pair" [.fresh 17,
    .app "senc" [.app "pair" [pkI, .app "senc" [epkI, keySc]], keySpcp]]]]]
def i10 : transition.Input := ⟨.isend, msg10.eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10

-- Step 11: $R finishes Resp_2 as responder for ($I, $R) -> AcceptedR(~ekR, $I, $R, epkI, epkR, keySpcp) at 32
def bs11 : TamarinDyLean.Replay.Bindings :=
  [(⟨"ekR", .fresh⟩, .fresh 16), (⟨"cookie", .fresh⟩, .fresh 17), (⟨"ltkR", .fresh⟩, .fresh 5),
   (⟨"X", .msg⟩, epkI), (⟨"pkI", .msg⟩, pkI),
   (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i11 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [19, 31])⟩
def s11 : ExecTrace := runStep transition s10 i11

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1
  (TamarinDyLean.Replay.wf sig Register_pk.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2
  (TamarinDyLean.Replay.wf sig Register_pk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3
  (TamarinDyLean.Replay.wf sig Init_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4
  (Deriv.sound sig s3
    (.app "pair" [.pub "$I", .app "pair" [.pub "$R",
      .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 13]]],
                   .app "snd" [.app "snd" [.app "snd" [.sent 13]]]]]]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5
  (TamarinDyLean.Replay.wf sig Resp_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6
  (Deriv.sound sig s5
    (.app "pair" [.pub "$I", .app "pair" [.pub "$R", .app "snd" [.app "snd" [.sent 20]]]]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7
  (TamarinDyLean.Replay.wf sig Init_2.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8
  (TamarinDyLean.Replay.wf sig Sessionkey_Reveal.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9
  (Deriv.sound sig s8 (.sent 27) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10
  (Deriv.sound sig s9
    (.app "pair" [.pub "$I", .app "pair" [.pub "$R",
      .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 25]]],
        .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 25]]]],
          .app "senc" [.app "pair" [.sent 4,
            .app "snd" [.app "sdec" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 25]]]], .sent 27]]],
            .sent 27]]]]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11
  (TamarinDyLean.Replay.wf sig Resp_2.deep bs11 (by native_decide) (by native_decide))

#tamarin_model_correspondence

theorem reachable : s11.Reachable transition := r11
theorem linear : Linear TamarinDyLean.DFact s11 := linear_of_nodup s11 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s11 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem KI_Perfect_Forward_Secrecy_R_refutation : ¬ KI_Perfect_Forward_Secrecy_R := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s11) (by native_decide)
    (((semantics_iff KI_Perfect_Forward_Secrecy_R.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s11 reachable linear restrictions_hold)

end DJB.Replay
