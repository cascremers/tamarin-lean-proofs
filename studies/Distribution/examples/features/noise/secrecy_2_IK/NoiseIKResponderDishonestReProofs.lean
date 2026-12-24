import Distribution.examples.features.noise.secrecy_2_IK.ReplayModel

set_option tamarin.corpusLemmas true
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

namespace secrecy_2_IK.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"key", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"s", .fresh⟩, .fresh 0)]
def i2 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"key", .fresh⟩, .fresh 6)]
def i3 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"e", .fresh⟩, .fresh 10)]
def i4 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.pub "p" : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 17), (⟨"ltk", .fresh⟩, .fresh 0), (⟨"me", .msg⟩, .app "exp" [.pub "g", .fresh 0]), (⟨"prologue", .msg⟩, .pub "p")]
def i6 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [2, 16])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"s", .fresh⟩, .fresh 0), (⟨"id", .msg⟩, .fresh 17), (⟨"prologue", .msg⟩, .pub "p")]
def i7 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [20])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.app "exp" [.pub "g", .pub "re"], .app "pair" [.app "aead" [.app "kdf2" [.app "pair" [.pub "IK", .app "exp" [.pub "g", .app "mult" [.fresh 0, .pub "re"]]]], .pub "0", .app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.pub "IK", .pub "p"]], .app "exp" [.pub "g", .fresh 0]]], .app "exp" [.pub "g", .pub "re"]]], .app "exp" [.pub "g", .fresh 6]], .app "aead" [.app "kdf2" [.app "pair" [.app "kdf1" [.app "pair" [.pub "IK", .app "exp" [.pub "g", .app "mult" [.fresh 0, .pub "re"]]]], .app "exp" [.pub "g", .app "mult" [.fresh 0, .fresh 6]]]], .pub "0", .app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.pub "IK", .pub "p"]], .app "exp" [.pub "g", .fresh 0]]], .app "exp" [.pub "g", .pub "re"]]], .app "aead" [.app "kdf2" [.app "pair" [.pub "IK", .app "exp" [.pub "g", .app "mult" [.fresh 0, .pub "re"]]]], .pub "0", .app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.pub "IK", .pub "p"]], .app "exp" [.pub "g", .fresh 0]]], .app "exp" [.pub "g", .pub "re"]]], .app "exp" [.pub "g", .fresh 6]]]], .pub "pay"]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "pair" [.app "exp" [.pub "g", .pub "re"], .app "pair" [.app "aead" [.app "kdf2" [.app "pair" [.pub "IK", .app "exp" [.pub "g", .app "mult" [.fresh 0, .pub "re"]]]], .pub "0", .app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.pub "IK", .pub "p"]], .app "exp" [.pub "g", .fresh 0]]], .app "exp" [.pub "g", .pub "re"]]], .app "exp" [.pub "g", .fresh 6]], .app "aead" [.app "kdf2" [.app "pair" [.app "kdf1" [.app "pair" [.pub "IK", .app "exp" [.pub "g", .app "mult" [.fresh 0, .pub "re"]]]], .app "exp" [.pub "g", .app "mult" [.fresh 0, .fresh 6]]]], .pub "0", .app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.pub "IK", .pub "p"]], .app "exp" [.pub "g", .fresh 0]]], .app "exp" [.pub "g", .pub "re"]]], .app "aead" [.app "kdf2" [.app "pair" [.pub "IK", .app "exp" [.pub "g", .app "mult" [.fresh 0, .pub "re"]]]], .pub "0", .app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.pub "IK", .pub "p"]], .app "exp" [.pub "g", .fresh 0]]], .app "exp" [.pub "g", .pub "re"]]], .app "exp" [.pub "g", .fresh 6]]]], .pub "pay"]]])]
def i9 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [24])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"s", .fresh⟩, .fresh 0), (⟨"ck", .msg⟩, .pub "IK"), (⟨"hash", .msg⟩, .app "h" [.app "pair" [.app "h" [.app "pair" [.pub "IK", .pub "p"]], .app "exp" [.pub "g", .fresh 0]]]), (⟨"id", .msg⟩, .fresh 17), (⟨"payload", .msg⟩, .pub "pay"), (⟨"re0", .msg⟩, .pub "re"), (⟨"rs4", .msg⟩, .fresh 6)]
def i10 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [22, 26])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 17), (⟨"me", .msg⟩, .app "exp" [.pub "g", .fresh 0]), (⟨"msg", .msg⟩, .pub "pay")]
def i11 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [19, 31])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 17), (⟨"me", .msg⟩, .app "exp" [.pub "g", .fresh 0]), (⟨"msg", .msg⟩, .fresh 34), (⟨"peer", .msg⟩, .app "exp" [.pub "g", .fresh 6]), (⟨"re", .msg⟩, .app "exp" [.pub "g", .pub "re"])]
def i12 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [33, 28, 29])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"e0", .fresh⟩, .fresh 10), (⟨"s", .fresh⟩, .fresh 0), (⟨"ck", .msg⟩, .app "kdf1" [.app "pair" [.app "kdf1" [.app "pair" [.pub "IK", .app "exp" [.pub "g", .app "mult" [.fresh 0, .pub "re"]]]], .app "exp" [.pub "g", .app "mult" [.fresh 0, .fresh 6]]]]), (⟨"hash", .msg⟩, .app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.pub "IK", .pub "p"]], .app "exp" [.pub "g", .fresh 0]]], .app "exp" [.pub "g", .pub "re"]]], .app "aead" [.app "kdf2" [.app "pair" [.pub "IK", .app "exp" [.pub "g", .app "mult" [.fresh 0, .pub "re"]]]], .pub "0", .app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.pub "IK", .pub "p"]], .app "exp" [.pub "g", .fresh 0]]], .app "exp" [.pub "g", .pub "re"]]], .app "exp" [.pub "g", .fresh 6]]]], .app "aead" [.app "kdf2" [.app "pair" [.app "kdf1" [.app "pair" [.pub "IK", .app "exp" [.pub "g", .app "mult" [.fresh 0, .pub "re"]]]], .app "exp" [.pub "g", .app "mult" [.fresh 0, .fresh 6]]]], .pub "0", .app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.pub "IK", .pub "p"]], .app "exp" [.pub "g", .fresh 0]]], .app "exp" [.pub "g", .pub "re"]]], .app "aead" [.app "kdf2" [.app "pair" [.pub "IK", .app "exp" [.pub "g", .app "mult" [.fresh 0, .pub "re"]]]], .pub "0", .app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.pub "IK", .pub "p"]], .app "exp" [.pub "g", .fresh 0]]], .app "exp" [.pub "g", .pub "re"]]], .app "exp" [.pub "g", .fresh 6]]]], .pub "pay"]]]), (⟨"id", .msg⟩, .fresh 17), (⟨"k", .msg⟩, .app "kdf2" [.app "pair" [.app "kdf1" [.app "pair" [.pub "IK", .app "exp" [.pub "g", .app "mult" [.fresh 0, .pub "re"]]]], .app "exp" [.pub "g", .app "mult" [.fresh 0, .fresh 6]]]]), (⟨"payload", .msg⟩, .fresh 34), (⟨"re", .msg⟩, .pub "re"), (⟨"rs", .msg⟩, .fresh 6)]
def i13 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [30, 37, 12])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "pair" [.app "exp" [.pub "g", .fresh 10], .app "aead" [.app "kdf2" [.app "pair" [.app "kdf1" [.app "pair" [.app "kdf1" [.app "pair" [.app "kdf1" [.app "pair" [.pub "IK", .app "exp" [.pub "g", .app "mult" [.fresh 0, .pub "re"]]]], .app "exp" [.pub "g", .app "mult" [.fresh 0, .fresh 6]]]], .app "exp" [.pub "g", .app "mult" [.fresh 10, .pub "re"]]]], .app "exp" [.pub "g", .app "mult" [.fresh 10, .fresh 6]]]], .pub "0", .app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.pub "IK", .pub "p"]], .app "exp" [.pub "g", .fresh 0]]], .app "exp" [.pub "g", .pub "re"]]], .app "aead" [.app "kdf2" [.app "pair" [.pub "IK", .app "exp" [.pub "g", .app "mult" [.fresh 0, .pub "re"]]]], .pub "0", .app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.pub "IK", .pub "p"]], .app "exp" [.pub "g", .fresh 0]]], .app "exp" [.pub "g", .pub "re"]]], .app "exp" [.pub "g", .fresh 6]]]], .app "aead" [.app "kdf2" [.app "pair" [.app "kdf1" [.app "pair" [.pub "IK", .app "exp" [.pub "g", .app "mult" [.fresh 0, .pub "re"]]]], .app "exp" [.pub "g", .app "mult" [.fresh 0, .fresh 6]]]], .pub "0", .app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.pub "IK", .pub "p"]], .app "exp" [.pub "g", .fresh 0]]], .app "exp" [.pub "g", .pub "re"]]], .app "aead" [.app "kdf2" [.app "pair" [.pub "IK", .app "exp" [.pub "g", .app "mult" [.fresh 0, .pub "re"]]]], .pub "0", .app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.pub "IK", .pub "p"]], .app "exp" [.pub "g", .fresh 0]]], .app "exp" [.pub "g", .pub "re"]]], .app "exp" [.pub "g", .fresh 6]]]], .pub "pay"]]], .app "exp" [.pub "g", .fresh 10]]], .fresh 34]])]
def i14 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [41])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"s", .fresh⟩, .fresh 6)]
def i15 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [8])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.fresh 34 : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig secrecy_2_IK.static_keygen.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig secrecy_2_IK.static_reveal.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig secrecy_2_IK.static_keygen.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig secrecy_2_IK.ephemeral_keygen.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.pub "p") _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig secrecy_2_IK.Create_Responder.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig secrecy_2_IK.Init_Handshake_Responder.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.app "exp" [.pub "g", .pub "re"], .app "pair" [.app "aead" [.app "kdf2" [.app "pair" [.pub "IK", .app "exp" [.app "exp" [.pub "g", .pub "re"], .sent 5]]], .pub "0", .app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.pub "IK", .pub "p"]], .sent 3]], .app "exp" [.pub "g", .pub "re"]]], .sent 9], .app "aead" [.app "kdf2" [.app "pair" [.app "kdf1" [.app "pair" [.pub "IK", .app "exp" [.app "exp" [.pub "g", .pub "re"], .sent 5]]], .app "exp" [.sent 9, .sent 5]]], .pub "0", .app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.pub "IK", .pub "p"]], .sent 3]], .app "exp" [.pub "g", .pub "re"]]], .app "aead" [.app "kdf2" [.app "pair" [.pub "IK", .app "exp" [.app "exp" [.pub "g", .pub "re"], .sent 5]]], .pub "0", .app "h" [.app "pair" [.app "h" [.app "pair" [.app "h" [.app "pair" [.pub "IK", .pub "p"]], .sent 3]], .app "exp" [.pub "g", .pub "re"]]], .sent 9]]], .pub "pay"]]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig secrecy_2_IK.channel_receive.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig secrecy_2_IK.Handshake_Responder_Recv_1.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig secrecy_2_IK.Instrumentation_Responder_1.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig secrecy_2_IK.Instrumentation_Responder_2.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig secrecy_2_IK.Handshake_Responder_Snd_2.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig secrecy_2_IK.channel_send.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig secrecy_2_IK.static_reveal.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.app "decrypt" [.app "kdf2" [.app "pair" [.app "kdf1" [.app "pair" [.app "kdf1" [.app "pair" [.app "kdf1" [.app "pair" [.pub "IK", .app "exp" [.app "exp" [.pub "g", .pub "re"], .sent 5]]], .app "exp" [.sent 9, .sent 5]]], .app "exp" [.app "fst" [.sent 43], .pub "re"]]], .app "exp" [.app "fst" [.sent 43], .sent 45]]], .pub "0", .app "snd" [.sent 43]]) _ (by native_decide))

#tamarin_model_correspondence

theorem reachable : s16.Reachable transition := r16
theorem linear : Linear TamarinDyLean.DFact s16 := linear_of_nodup s16 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s16 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem refute_Secrecy_IK_2_for_Responder_unless_dishonest_rs_or_reveal_e_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_Before_end : ¬ Secrecy_IK_2_for_Responder_unless_dishonest_rs_or_reveal_e_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_Before_end := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s16) (by native_decide)
    (((semantics_iff Secrecy_IK_2_for_Responder_unless_dishonest_rs_or_reveal_e_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_Before_end.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s16 reachable linear restrictions_hold)

end secrecy_2_IK.Replay
