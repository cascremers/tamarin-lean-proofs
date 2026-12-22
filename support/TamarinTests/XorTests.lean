/-
  Tests of exclusive or: the operators `XOR` and `⊕` of the DSL are Tamarin's `xor`, with
  Tamarin's associativity and precedence; and the equations of Tamarin's builtin `xor` hold
  for the values that `app` builds (its normal form, `Tamarin.mkXor`).
-/
import TamarinDyLean.ProofFixture

#tamarin_proof_fixture

theory XorChecks begin
builtins: xor, hashing
rule R: [ Fr(~a), Fr(~b) ] -[ A(~a XOR ~b) ]-> [ Out(~a ⊕ ~b) ]
end

/-! The operators: `XOR` and `⊕` associate to the left, bind more tightly than the multiset
    union `+` and less tightly than `*`, and `zero` is the unit. The two theories have the
    same rule, written with operators and with function applications. -/

theory XorOps begin
builtins: xor, diffie-hellman, multiset
rule R: [ Fr(~a), Fr(~b), In(X) ]
  -[ A(~a XOR ~b ⊕ X, ~a * ~b XOR X), B(X + ~a XOR ~b, zero) ]->
  [ Out(~a ⊕ (~b ⊕ zero)) ]
end

theory XorFuns begin
builtins: xor, diffie-hellman, multiset
rule R: [ Fr(~a), Fr(~b), In(X) ]
  -[ A(xor(xor(~a, ~b), X), xor(mult(~a, ~b), X)), B(union(X, xor(~a, ~b)), zero) ]->
  [ Out(xor(~a, xor(~b, zero))) ]
end

#guard XorOps.R.msr = XorFuns.R.msr

namespace XorChecks.Tests

open DY Tamarin
open Tamarin.Notation

/-- The values of `xor` and `zero`, with the fresh values `a`, `b`, `c`. -/
def xo (x y : Bytes) : Bytes := xor(x, y)
def z : Bytes := zero()
def a : Bytes := freshValue 1
def b : Bytes := freshValue 2
def c : Bytes := freshValue 3

-- Associative and commutative.
#guard xo a b = xo b a
#guard xo (xo a b) c = xo a (xo b c)
#guard xo (xo c a) b = xo a (xo b c)
-- Tamarin's rules: `x ⊕ zero = x`, `x ⊕ x = zero`, `x ⊕ x ⊕ y = y`.
#guard xo a z = a
#guard xo z a = a
#guard xo z z = z
#guard xo a a = z
#guard xo a (xo a b) = b
#guard xo (xo a b) a = b
-- Consequences: cancellation across sums, and an odd number of copies.
#guard xo (xo a b) (xo b c) = xo a c
#guard xo (xo a b) (xo a b) = z
#guard xo (xo a a) a = a
#guard xo (xo a b) (xo (xo a b) c) = c
-- Other symbols are elements: values below them are normalised, but not cancelled across.
#guard xo h(xo a b) h(xo b a) = z
#guard xo h(a) a ≠ z
#guard xo h(xo a a) h(z) = z
-- The normal form: flat, sorted, without `zero`.
#guard spthyOf (xo (xo c a) (xo b z)) = "xor(~n1, ~n2, ~n3)"
#guard spthyOf (xo a (xo a b)) = "~n2"
#guard spthyOf (xo a a) = "zero"

end XorChecks.Tests
