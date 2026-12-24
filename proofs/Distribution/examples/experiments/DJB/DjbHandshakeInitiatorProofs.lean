import Distribution.examples.experiments.DJB.Theory
import TamarinDyLean.Replay.Semantics

#tamarin_dylean DJB.deep as DJB.Replay

namespace DJB.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base

/-- Register_pk in the honest DJB handshake. -/
def bs1 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "Alice"),
   (⟨"ltk", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1
  (TamarinDyLean.Replay.wf sig Register_pk.deep bs1 (by decide +kernel) (by native_decide))

/-- Register_pk in the honest DJB handshake. -/
def bs2 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "Bob"),
   (⟨"ltk", .fresh⟩, .fresh 5)]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2
  (TamarinDyLean.Replay.wf sig Register_pk.deep bs2 (by decide +kernel) (by native_decide))

/-- Init_1 in the honest DJB handshake. -/
def bs3 : TamarinDyLean.Replay.Bindings :=
  [(⟨"I", .pub⟩, .pub "Alice"),
   (⟨"R", .pub⟩, .pub "Bob"),
   (⟨"ekI", .fresh⟩, .fresh 10),
   (⟨"ltkI", .fresh⟩, .fresh 0),
   (⟨"pkR", .msg⟩, .app "exp" [.pub "g", .fresh 5])]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2, 8])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3
  (TamarinDyLean.Replay.wf sig Init_1.deep bs3 (by decide +kernel) (by native_decide))

def i4 : transition.Input :=
  ⟨.isend, (.app "pair" [.pub "Alice", .app "pair" [.pub "Bob", .app "pair" [.app "exp" [.pub "g", .fresh 10], .app "senc" [.pub "0", .app "h" [.app "exp" [.app "exp" [.pub "g", .fresh 5], .fresh 10]]]]]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4
  (Deriv.sound sig s3 (.sent 13) _ (by native_decide))

/-- Resp_1 in the honest DJB handshake. -/
def bs5 : TamarinDyLean.Replay.Bindings :=
  [(⟨"I", .pub⟩, .pub "Alice"),
   (⟨"R", .pub⟩, .pub "Bob"),
   (⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 10]),
   (⟨"ltkR", .fresh⟩, .fresh 5),
   (⟨"ekR", .fresh⟩, .fresh 16),
   (⟨"cookie", .fresh⟩, .fresh 17),
   (⟨"pkI", .msg⟩, .app "exp" [.pub "g", .fresh 0]),
   (⟨"X", .msg⟩, .app "exp" [.pub "g", .fresh 10])]
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [7, 3, 15])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5
  (TamarinDyLean.Replay.wf sig Resp_1.deep bs5 (by decide +kernel) (by native_decide))

def i6 : transition.Input :=
  ⟨.isend, (.app "pair" [.pub "Bob", .app "pair" [.pub "Alice", .app "senc" [.app "pair" [.app "exp" [.pub "g", .fresh 16], .fresh 17], .app "h" [.app "exp" [.app "exp" [.pub "g", .fresh 10], .fresh 5]]]]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6
  (Deriv.sound sig s5 (.sent 20) _ (by native_decide))

/-- Init_2 in the honest DJB handshake. -/
def bs7 : TamarinDyLean.Replay.Bindings :=
  [(⟨"I", .pub⟩, .pub "Alice"),
   (⟨"R", .pub⟩, .pub "Bob"),
   (⟨"ltkI", .fresh⟩, .fresh 0),
   (⟨"ekI", .fresh⟩, .fresh 10),
   (⟨"pkR", .msg⟩, .app "exp" [.pub "g", .fresh 5]),
   (⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 16]),
   (⟨"cookie", .msg⟩, .fresh 17)]
def i7 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [12, 22])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7
  (TamarinDyLean.Replay.wf sig Init_2.deep bs7 (by decide +kernel) (by native_decide))

#tamarin_model_correspondence

/-- The honest handshake reaches acceptance with both long-term keys unrevealed. -/
theorem Reachable_I_refutation : ¬ Reachable_I := by
  intro valid
  have noAcceptance := (semantics_iff Reachable_I.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    valid s7 r7 (linear_of_nodup s7 (by native_decide))
    (TamarinDyLean.Replay.restrictions _ _ (by native_decide))
  exact TamarinDyLean.ev_false (actionAt_iff s7) (by native_decide) noAcceptance

end DJB.Replay
