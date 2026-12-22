import TamarinIntegration.AlgebraCheck
import TamarinDyLean.Replay.Kernel
import TamarinDyLean.DyLean

set_option autoImplicit false

/-! A public mask cancels in an attacker recipe for a fresh value received on the trace. -/
namespace XorReplayTests
open Tamarin DY
open Tamarin.Replay.Algebra

def theory : Semantics.Theory := ⟨Semantics.Signature.exclusiveOr, [], [], []⟩
#tamarin_dylean theory as Model
namespace Model

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private def unmask : Deriv := .app "xor" [.pub "pad", .app "xor" [.sent 1, .pub "pad"]]

private def i1 : transition.Input := ⟨.random, 32⟩
private def s1 : ExecTrace := runStep transition Trace.empty i1
private def target : GTerm := .fresh 0
private def i2 : transition.Input := ⟨.isend, target.eval sig⟩
def statement : Prop := (runStep transition s1 i2).Reachable transition

example : unmask.value sig Trace.empty = none := by tamarin_trace_check

theorem reachable : statement := by
  apply reachable_step (reachable_step .base i1 trivial) i2
  apply Deriv.sound sig s1 unmask
  apply value_of_recipe sig s1 unmask [(1, target)] target (by first | decide +kernel | cbv)
  · first | rfl | cbv
  · tamarin_algebra

#tamarin_check_axioms reachable
end Model
end XorReplayTests
