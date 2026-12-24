import Distribution.examples.experiments.DJB.Theory
import Distribution.examples.experiments.DJB.DjbHandshakeInitiatorProofs

namespace DJB.Replay
open DY Tamarin

def i8 : transition.Input :=
  ⟨.isend, (.app "pair" [.pub "Alice", .app "pair" [.pub "Bob", .app "pair" [.app "exp" [.pub "g", .fresh 10], .app "pair" [.fresh 17, .app "senc" [.app "pair" [.app "exp" [.pub "g", .fresh 0], .app "senc" [.app "exp" [.pub "g", .fresh 10], .app "h" [.app "exp" [.app "exp" [.pub "g", .fresh 5], .fresh 0]]]], .app "h" [.app "exp" [.app "exp" [.pub "g", .fresh 16], .fresh 10]]]]]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8
  (Deriv.sound sig s7 (.sent 25) _ (by native_decide))

/-- Resp_2 in the honest DJB handshake. -/
def bs9 : TamarinDyLean.Replay.Bindings :=
  [(⟨"I", .pub⟩, .pub "Alice"),
   (⟨"R", .pub⟩, .pub "Bob"),
   (⟨"ltkR", .fresh⟩, .fresh 5),
   (⟨"ekR", .fresh⟩, .fresh 16),
   (⟨"X", .msg⟩, .app "exp" [.pub "g", .fresh 10]),
   (⟨"pkI", .msg⟩, .app "exp" [.pub "g", .fresh 0]),
   (⟨"cookie", .fresh⟩, .fresh 17)]
def i9 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [19, 27])⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9
  (TamarinDyLean.Replay.wf sig Resp_2.deep bs9 (by decide +kernel) (by native_decide))

/-- The honest handshake reaches acceptance with both long-term keys unrevealed. -/
theorem Reachable_R_refutation : ¬ Reachable_R := by
  intro valid
  have noAcceptance := (semantics_iff Reachable_R.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    valid s9 r9 (linear_of_nodup s9 (by native_decide))
    (TamarinDyLean.Replay.restrictions _ _ (by native_decide))
  exact TamarinDyLean.ev_false (actionAt_iff s9) (by native_decide) noAcceptance

end DJB.Replay
