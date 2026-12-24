import TamarinIntegration.AlgebraCheck
import TamarinDyLean.Replay.Kernel
import TamarinDyLean.DyLean

set_option autoImplicit false

/-! A replay step with a genuine rewrite, and checks on the boundaries of the
encoding. The projection and the resulting reachability theorem use the bridge
explicitly, so falling back to native evaluation cannot make this test pass. -/
namespace AlgebraReplayTests
open Tamarin DY
open Tamarin.Replay.Algebra

def theory : Semantics.Theory := ⟨Semantics.Signature.pairing, [], [], []⟩
#tamarin_dylean theory as Model
namespace Model

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private def a : GTerm := .pub "a"
private def b : GTerm := .pub "b"
private def project : Deriv := .app "fst" [.app "pair" [.sent 1, .pub "b"]]

private def i1 : transition.Input := ⟨.random, 32⟩
private def s1 : ExecTrace := runStep transition Trace.empty i1
private def target : GTerm := .fresh 0
private def i2 : transition.Input := ⟨.isend, target.eval sig⟩
def statement : Prop := (runStep transition s1 i2).Reachable transition

theorem reachable : statement := by
  apply reachable_step (reachable_step .base i1 trivial) i2
  apply Deriv.sound sig s1 project
  apply value_of_recipe sig s1 project [(1, target)] target (by first | decide +kernel | cbv)
  · first | rfl | cbv
  · tamarin_algebra

-- `union` is free unless the signature declares the multiset builtin.
private def bag (x y : GTerm) : GTerm := .app "union" [x,y]
#guard sameNormalForm Semantics.Signature.multisets (bag a b) (bag b a) 100
#guard !(sameNormalForm { funs := [⟨"union", 2, false⟩] } (bag a b) (bag b a) 100)
#guard !(sameNormalForm sig (.pub "0") (.fresh 0) 100)
#guard !(sameNormalForm sig (.app "missing" []) (.app "missing" []) 100)
#guard !(sameNormalForm sig (.app "fst" [a,b]) a 100)
-- A user AC operator with cancellation needs its completion rule to certify.
private def plusSig : Semantics.Signature :=
  { funs := [⟨"plus", 2, false⟩, ⟨"z", 0, false⟩], ac := [⟨"plus", some "z", none⟩] }
#guard certified plusSig 100
#guard sameNormalForm plusSig (.app "plus" [a, .app "plus" [a,b]]) b 100
#guard sameNormalForm Semantics.Signature.diffieHellman
  (.app "exp" [.app "exp" [a,b],a]) (.app "exp" [a,.app "mult" [b,a]]) 100

-- Replay certifies each of the eight backend completion rules from the public DH axioms.
#guard Semantics.dhCompletionRules.all (schemaChecks Semantics.dhBasis)
#guard sameNormalForm Semantics.Signature.diffieHellman (.app "inv" [.app "inv" [a]]) a 100

-- The rewrite preserves root stability and has joinable critical pairs, although
-- its right-hand side is not a subterm of the left-hand side.
private def convergentSig : Semantics.Signature where
  funs := [⟨"f", 1, false⟩, ⟨"g", 1, false⟩]
  rules := [⟨.app "f" [.var 0], .app "g" [.var 0]⟩]

theorem convergentBytes :
    (.app "f" [a] : GTerm).eval convergentSig = (.app "g" [a] : GTerm).eval convergentSig := by
  tamarin_algebra

#tamarin_check_axioms convergentBytes

-- Audit the transitive dependencies, including the backend contract.
#tamarin_check_axioms reachable
end Model
end AlgebraReplayTests
