/-
  Tests of Diffie-Hellman: the operators `^`, `*` and `1` of the DSL are Tamarin's
  `exp`, `mult` and `one`, with Tamarin's associativity and precedence; and the equations
  of Tamarin's builtin `diffie-hellman` hold for the values that `app` builds (its normal
  form, `Tamarin.dhApp`).
-/
import TamarinDyLean.ProofFixture

#tamarin_proof_fixture

theory DHChecks begin
builtins: diffie-hellman, hashing
rule R: [ Fr(~a) ] -[ A(exp("g", ~a)) ]-> [ Out(exp("g", ~a)) ]
end

/-! The operators: `^` and `*` associate to the left, `^` binds more tightly than `*`,
    and `1` is `one`. The two theories have the same rule, written with operators and with
    function applications. -/

theory DHOps begin
builtins: diffie-hellman
rule R: [ Fr(~a), Fr(~b), In(X) ]
  -[ A("g"^~a^~b * 1, X^inv(~a) * ~b * X), B(X * ~a ^ ~b, (X * ~a) ^ ~b, X ^ 1) ]->
  [ Out(("g"^~a)^~b) ]
end

theory DHFuns begin
builtins: diffie-hellman
rule R: [ Fr(~a), Fr(~b), In(X) ]
  -[ A(mult(exp(exp("g", ~a), ~b), one), mult(mult(exp(X, inv(~a)), ~b), X)),
     B(mult(X, exp(~a, ~b)), exp(mult(X, ~a), ~b), exp(X, one)) ]->
  [ Out(exp(exp("g", ~a), ~b)) ]
end

#guard DHOps.R.msr = DHFuns.R.msr

namespace DHChecks.Tests

open DY Tamarin
open Tamarin.Notation

/-- The values of `exp`, `mult`, `inv` and `one`, with the fresh values `a`, `b`, `c`. -/
def ex (x y : Bytes) : Bytes := x ^ₜ y
def mu (x y : Bytes) : Bytes := mult(x, y)
def iv (x : Bytes) : Bytes := inv(x)
def one : Bytes := one()
def neutral : Bytes := DH_neutral()
def g : Bytes := pub "g"
def a : Bytes := freshValue 1
def b : Bytes := freshValue 2
def c : Bytes := freshValue 3

-- Exponentiation: `(x^y)^z = x^(y*z)`, `x^1 = x`, `DH_neutral^x = DH_neutral`.
#guard ex (ex g a) b = ex g (mu a b)
#guard ex (ex g a) b = ex (ex g b) a
#guard ex (ex g a) (iv a) = g
#guard ex g one = g
#guard ex neutral a = neutral
#guard ex (ex (ex g a) b) (iv (mu a b)) = g
-- The group of exponents: `mult` is associative and commutative, with unit and inverse.
#guard mu a b = mu b a
#guard mu (mu a b) c = mu a (mu b c)
#guard mu a one = a
#guard mu a (iv a) = one
#guard iv (iv a) = a
#guard iv one = one
#guard mu (iv a) (iv b) = iv (mu a b)
#guard mu (iv (mu a b)) b = iv a
#guard iv (mu (iv a) b) = mu a (iv b)
#guard mu a (mu (iv a) b) = b
-- Other symbols are atoms of the group: a hash is not cancelled by an unrelated inverse.
#guard mu h(a) (iv a) ≠ h(one)
-- The normal form: positive atoms, times one inverse of the negative ones, sorted.
#guard spthyOf (mu (mu a a) (iv (mu c b))) = "mult(inv(mult(~n2, ~n3)), ~n1, ~n1)"
#guard spthyOf (ex g (mu b a)) = "exp('g', mult(~n1, ~n2))"

end DHChecks.Tests
