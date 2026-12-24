import Distribution.examples.jcs18.dnp3_amoah_attack.ReplayModel
import Distribution.examples.jcs18.dnp3_amoah_attack.Replay.asdu_agreement_implies_mode_agreement

set_option tamarin.corpusLemmas true
set_option maxRecDepth 8192

namespace DNP3_incorrect.Replay
open DY Tamarin

namespace UniqueAttack

-- Step 22: CountUp ~oid from h(h(h('0'))) to h(h(h(h('0')))) (handle 46 -> L_CounterValue at 96).
def bs22 : TamarinDyLean.Replay.Bindings :=
  [(⟨"id", .fresh⟩, .fresh 7), (⟨"val", .msg⟩, .app "h" [.app "h" [.app "h" [.pub "0"]]])]
def i22 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [46])⟩
def s22 : ExecTrace := runStep transition s21 i22
theorem r22 : s22.Reachable transition := reachable_step r21 i22
  (TamarinDyLean.Replay.wf sig CountUp.deep bs22 (by native_decide) (by native_decide))

-- Step 23: Replay the exact same AR from step 20 (Out at 89 -> In at 99).
def i23 : transition.Input :=
  ⟨.isend, (.app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .app "hmac" [.app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .fresh 75]], .pub "$ASDU"]], .fresh 52]]] : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
theorem r23 : s23.Reachable transition := reachable_step r22 i23
  (Deriv.sound sig s22 (.app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .app "snd" [.app "snd" [.sent 89]]]]) _ (by native_decide))

-- Step 24: A4_idle_receive_C_AC_aggressive accepts the replayed AR a second time with uCSQ != h(CSQ).
def bs24 : TamarinDyLean.Replay.Bindings :=
  [(⟨"linkid", .fresh⟩, .fresh 12), (⟨"oid", .fresh⟩, .fresh 7), (⟨"os", .fresh⟩, .fresh 64),
   (⟨"ou", .fresh⟩, .fresh 9), (⟨"AC", .msg⟩, .app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .fresh 75]]),
   (⟨"AK", .msg⟩, .fresh 2), (⟨"CDSK", .msg⟩, .fresh 52),
   (⟨"CSQ", .msg⟩, .app "h" [.app "h" [.app "h" [.pub "0"]]]),
   (⟨"KSQ", .msg⟩, .app "h" [.app "h" [.pub "0"]]), (⟨"MDSK", .msg⟩, .fresh 53),
   (⟨"mCS", .msg⟩, .app "pair" [.app "h" [.pub "0"], .pub "none"]),
   (⟨"uCSQ", .msg⟩, .app "h" [.app "h" [.pub "0"]]),
   (⟨"ASDU", .pub⟩, .pub "$ASDU"), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i24 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [93, 96, 68, 17, 79, 99])⟩
def s24 : ExecTrace := runStep transition s23 i24
theorem r24 : s24.Reachable transition := reachable_step r23 i24
  (TamarinDyLean.Replay.wf sig A4_idle_receive_C_AC_aggressive.deep bs24 (by native_decide) (by native_decide))

theorem linear : Linear TamarinDyLean.DFact s24 := linear_of_nodup s24 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s24 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

end UniqueAttack

theorem authed_sessions_unique_refutation : ¬ authed_sessions_unique := fun h =>
  TamarinDyLean.ev_false (actionAt_iff UniqueAttack.s24) (by native_decide)
    (((semantics_iff authed_sessions_unique.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      UniqueAttack.s24 UniqueAttack.r24 UniqueAttack.linear UniqueAttack.restrictions_hold)

end DNP3_incorrect.Replay
