import External.looping_signal_revealing.SignalRevealing.Theory
import TamarinDyLean.Replay.Semantics

set_option tamarin.corpusLemmas true

#tamarin_dylean SignalRevealing.deep as SignalRevealing.Replay
namespace SignalRevealing.Replay
open DY Tamarin

-- Generate both public-key bundles, then deliver the sender's first ciphertext.
def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 0),
  (⟨"prek", .fresh⟩, .fresh 1),
  (⟨"A", .pub⟩, .pub "A")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 7),
  (⟨"prek", .fresh⟩, .fresh 8),
  (⟨"A", .pub⟩, .pub "B")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 14),
  (⟨"ltk", .fresh⟩, .fresh 0),
  (⟨"m", .fresh⟩, .fresh 16),
  (⟨"x", .fresh⟩, .fresh 15),
  (⟨"ltpk", .msg⟩, .app "exp" [.pub "g", .fresh 7]),
  (⟨"prek", .msg⟩, .fresh 1),
  (⟨"prepk", .msg⟩, .app "exp" [.pub "g", .fresh 8]),
  (⟨"A", .pub⟩, .pub "A"),
  (⟨"B", .pub⟩, .pub "B")]
def i3 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [3, 11])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.app "exp" [.pub "g", .fresh 15], .app "senc" [.fresh 16, .app "kdf" [.app "pair" [.pub "mk", .app "kdf" [.app "pair" [.pub "ck", .app "kdf" [.app "pair" [.app "exp" [.app "exp" [.pub "g", .fresh 8], .fresh 0], .app "pair" [.app "exp" [.app "exp" [.pub "g", .fresh 7], .fresh 15], .app "exp" [.app "exp" [.pub "g", .fresh 8], .fresh 15]]]]]]]]]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 23),
  (⟨"ltk", .fresh⟩, .fresh 7),
  (⟨"prek", .fresh⟩, .fresh 8),
  (⟨"enc", .msg⟩, .app "senc" [.fresh 16, .app "kdf" [.app "pair" [.pub "mk", .app "kdf" [.app "pair" [.pub "ck", .app "kdf" [.app "pair" [.app "exp" [.app "exp" [.pub "g", .fresh 8], .fresh 0], .app "pair" [.app "exp" [.app "exp" [.pub "g", .fresh 7], .fresh 15], .app "exp" [.app "exp" [.pub "g", .fresh 8], .fresh 15]]]]]]]]]),
  (⟨"ltpk", .msg⟩, .app "exp" [.pub "g", .fresh 0]),
  (⟨"pc", .msg⟩, .app "exp" [.pub "g", .fresh 15]),
  (⟨"prepk", .msg⟩, .app "exp" [.pub "g", .fresh 1]),
  (⟨"A", .pub⟩, .pub "B"),
  (⟨"B", .pub⟩, .pub "A")]
def i5 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [10, 4, 22])⟩
def s5 : ExecTrace := runStep transition s4 i5

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig KeyGen.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig KeyGen.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig SenderStart.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.sent 20) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig ReceiverStart.deep bs5 (by native_decide) (by native_decide))

theorem reachable : s5.Reachable transition := r5

theorem linear : Linear TamarinDyLean.DFact s5 := linear_of_nodup s5 (by native_decide)

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s5 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem proof : SignalRevealing.Exec := by
  apply (semantics_iff SignalRevealing.Exec.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s5, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s5) (by native_decide)⟩

end SignalRevealing.Replay
