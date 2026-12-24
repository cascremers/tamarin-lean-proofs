import Distribution.examples.idbased.BP_IBS_3.Theory
import TamarinDyLean.Replay.Semantics

/- Only C's signing key is revealed. A accepts a response signed as C
carrying B's share. In versions 0–3 the signature returned by A also
completes B's session, whose first share has a known scalar. In version 4
the signature binds the peer, so B's separate session uses C as initiator.
The two aliveness claims still fail, without any AUTH reveal. -/
set_option tamarin.corpusLemmas true

#tamarin_dylean BP_IBS_3.deep as BP_IBS_3.Redirect
namespace BP_IBS_3.Redirect
open DY Tamarin
set_option maxRecDepth 8192
def version : Nat := 3
def printed : Bool := false
def s0 : ExecTrace := Trace.empty
def pub (s : String) : GTerm := .pub s
def pair (x y : GTerm) : GTerm := .app "pair" [x,y]
def point (x : GTerm) : GTerm := .app "pmult" [x,pub "P"]
def signKey (who : String) : GTerm := .app "IBPriv" [pub who,.fresh 4]
def identity (n : Nat) (who : String) : TamarinDyLean.Replay.Bindings := [(⟨"id",.fresh⟩,.fresh n),(⟨"Auth_IBMasterPrivateKey",.msg⟩,.fresh 0),(⟨"Sign_IBMasterPrivateKey",.msg⟩,.fresh 4),(⟨"A",.pub⟩,pub who)]
def owner (n : Nat) (who role : String) : TamarinDyLean.Replay.Bindings := [(⟨"id",.fresh⟩,.fresh n),(⟨role,.msg⟩,pub who),(⟨"Auth_pk",.msg⟩,point (.fresh 0)),(⟨"Auth_sk",.msg⟩,.app "IBPriv" [pub who,.fresh 0]),(⟨"Sign_pk",.msg⟩,.app "GetIBMasterPublicKey" [.fresh 4]),(⟨"Sign_sk",.msg⟩,signKey who)]
def peer := if version == 4 then "C" else "A"
def chosen := point (pub "r")
def a := point (.fresh 19)
def b := point (.fresh 25)
def response (x y : GTerm) : GTerm := if version < 2 then pair x y else pair (pub "Responder") (pair x (if version == 2 then y else pair y (pub "A")))
def forged : GTerm := .app "idsign" [response a b,signKey "C"]
def finalMsg : GTerm := .app "idsign" [(if version < 2 then b else pair (pub "Initiator") (if version == 4 then pair b (pub "B") else b)),signKey peer]
def hidden : GTerm := .app "pmult" [.fresh 25,point (.fresh 0)]
def session : GTerm := .app "KDF" [.app "em" (if printed then [chosen,hidden] else [hidden,chosen])]
def takeB : Deriv := .app "fst" [.app "snd" [.sent 28]]
def takeA : Deriv := .app "fst" [.sent 22]
def signData : Deriv := if version < 2 then .app "pair" [takeA,takeB] else .app "pair" [.pub "Responder",.app "pair" [takeA,if version == 2 then takeB else .app "pair" [takeB,.pub "A"]]]
def finalDeriv : Deriv := if version == 4 then .app "idsign" [.app "pair" [.pub "Initiator",.app "pair" [takeB,.pub "B"]],.sent 18] else .sent 32
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"IBMasterPrivateKey",.fresh⟩,.fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"IBMasterPrivateKey",.fresh⟩,.fresh 4)]
def i2 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := identity 8 "A"
def i3 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2,6])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := identity 11 "B"
def i4 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [2,6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := identity 14 "C"
def i5 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [2,6])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := owner 14 "C" "A"
def i6 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [16])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := (⟨"a",.fresh⟩,.fresh 19) :: owner 8 "A" "Ini"
def i7 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [10])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (pair chosen (pub peer) : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"b",.fresh⟩,.fresh 25),(⟨"Ini",.msg⟩,pub peer),(⟨"ini_share",.msg⟩,chosen)] ++ owner 11 "B" "Resp"
def i9 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [13,24])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (pair (pub "C") (pair b forged) : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"a",.fresh⟩,.fresh 19),(⟨"Resp",.msg⟩,pub "C"),(⟨"ini_share",.msg⟩,a),(⟨"resp_share",.msg⟩,b),(⟨"signature",.msg⟩,forged)] ++ owner 8 "A" "Ini"
def i11 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [21,30])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (finalMsg : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"Ini",.msg⟩,pub peer),(⟨"ini_share",.msg⟩,chosen),(⟨"resp_share",.msg⟩,b),(⟨"mIn",.msg⟩,finalMsg),(⟨"key",.msg⟩,session)] ++ owner 11 "B" "Resp"
def i13 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [27,34])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (session : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig create_IB_AUTH_PrivateKeyGenerator.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig create_IB_SIGN_PrivateKeyGenerator.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig create_IB_identity.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig create_IB_identity.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig create_IB_identity.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Reveal_IB_SIGN_privkey.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Initiator_1send.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.app "pmult" [.pub "r",.pub "P"],.pub peer]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Responder_1recv_send.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.pub "C",.app "pair" [takeB,.app "idsign" [signData,.sent 18]]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Initiator_2recv_send.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (finalDeriv) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Responder_2recv.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "KDF" [.app "em" [takeB,.app "pmult" [.pub "r",.app "snd" [.sent 3]]]]) _ (by native_decide))

#tamarin_model_correspondence
theorem reachable : s14.Reachable transition := r14
theorem linear : Linear TamarinDyLean.DFact s14 := linear_of_nodup s14 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s14 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem alivenessResponderNoAuthReveal_refutation : ¬ alivenessResponderNoAuthReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_3.alivenessResponderNoAuthReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)

theorem alivenessInitiatorNoAuthReveal_refutation : ¬ alivenessInitiatorNoAuthReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_3.alivenessInitiatorNoAuthReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)

theorem weakagreementResponderNoSignReveal_refutation : ¬ weakagreementResponderNoSignReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_3.weakagreementResponderNoSignReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)

theorem noninjectiveagreemenResponderNoSignReveal_refutation : ¬ noninjectiveagreemenResponderNoSignReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_3.noninjectiveagreemenResponderNoSignReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)

theorem injectiveagreementResponderNoSignReveal_refutation : ¬ injectiveagreementResponderNoSignReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_3.injectiveagreementResponderNoSignReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)

theorem Weak_Forward_Secrecy_key_refutation : ¬ Weak_Forward_Secrecy_key := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_3.Weak_Forward_Secrecy_key.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)

theorem Strong_Forward_Secrecy_key_refutation : ¬ Strong_Forward_Secrecy_key := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_3.Strong_Forward_Secrecy_key.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)

end BP_IBS_3.Redirect
