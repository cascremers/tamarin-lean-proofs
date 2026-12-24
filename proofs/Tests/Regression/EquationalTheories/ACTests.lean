/-
  Tests of user-defined AC symbols (`f/2 [AC]`, design document §14, item 38): a user-defined
  exclusive or (`xorr` with unit `zeroo`, as in the theories of `examples/csf26-ac`), a free AC
  symbol with an element destructor (`add` and `unionUD`, Tamarin's encoding of the multiset
  union), and an AC symbol without equations (`examples/regression/trace/issue914.spthy`). The
  equations hold for the values that `app` builds (its normal form, `Tamarin.mkAC`), and Tamarin's
  n-ary applications `f(a, b, c)` are one sum.
-/
import TamarinDyLean.ProofFixture

#tamarin_proof_fixture

theory ACChecks begin
functions: h/1, xorr/2 [AC, NDC], zeroo/0, add/2 [AC], unionUD/1 [destructor]
equations: xorr(xorr(x, y), x) = y, xorr(x, x) = zeroo, xorr(x, zeroo) = x,
  unionUD(add(x, y)) = x
rule R: [ Fr(~a), Fr(~b), Fr(~c) ] -[ A(xorr(~a, ~b, ~c)), B(add(~a, ~b, ~c)) ]-> [ Out(xorr(~a, ~b)) ]
end

/-! Tamarin's n-ary applications are one sum, as nested applications. -/

theory ACNested begin
functions: h/1, xorr/2 [AC, NDC], zeroo/0, add/2 [AC], unionUD/1 [destructor]
equations: xorr(xorr(x, y), x) = y, xorr(x, x) = zeroo, xorr(x, zeroo) = x,
  unionUD(add(x, y)) = x
rule R: [ Fr(~a), Fr(~b), Fr(~c) ] -[ A(xorr(xorr(~a, ~b), ~c)), B(add(add(~a, ~b), ~c)) ]-> [ Out(xorr(~a, ~b)) ]
end

#guard ACChecks.R.msr = ACNested.R.msr
#guard ACChecks.sig.ac = [⟨"xorr", some "zeroo", none⟩, ⟨"add", none, some "unionUD"⟩]
-- The element destructor is a destructor without equations in `rules`: the attacker cannot apply
-- it as a function (`canApply`, below; Tamarin has no construction rule for it), and takes the
-- elements of `add`-sums instead (`App.attackerKnows`).
#guard ACChecks.sig.destructors = ["unionUD"]
#guard ACChecks.sig.isPublic "add" 2 = true
#guard ACChecks.sig.spthy.endsWith
  "xorr(xorr(x0, x1), x0) = x1, xorr(x0, x0) = zeroo, xorr(x0, zeroo) = x0, unionUD(add(x0, x1)) = x0"

namespace ACChecks.Tests

open DY Tamarin
open Tamarin.Notation

def xo (x y : Bytes) : Bytes := xorr(x, y)
def ad (x y : Bytes) : Bytes := add(x, y)
def z : Bytes := zeroo()
def a : Bytes := freshValue 1
def b : Bytes := freshValue 2
def c : Bytes := freshValue 3

-- A user-defined exclusive or: associative and commutative, and Tamarin's equations
-- `xorr(x, zeroo) = x`, `xorr(x, x) = zeroo`, `xorr(xorr(x, y), x) = y` modulo AC.
#guard xo a b = xo b a
#guard xo (xo a b) c = xo a (xo b c)
#guard xo a z = a
#guard xo z z = z
#guard xo a a = z
#guard xo (xo a b) a = b
#guard xo (xo a b) (xo b c) = xo a c
#guard xo h(xo a b) h(xo b a) = z
#guard xo h(a) a ≠ z
#guard spthyOf (xo a (xo a b)) = "~n2"
#guard spthyOf (xo a a) = "zeroo"
-- A free AC symbol: flattened and sorted, no cancellation.
#guard ad a b = ad b a
#guard ad (ad a b) c = ad a (ad b c)
#guard ad (ad c a) b = ad (ad a b) c
#guard ad a a ≠ a
#guard ad a z ≠ a
#guard spthyOf (ad (ad c a) b) = "add(~n1, ~n2, ~n3)"
-- The attacker cannot apply the element destructor, not even to a sum.
#guard sig.canApply "unionUD" [ad a b] = false
#guard sig.canApply "add" [a, b] = true
-- The two symbols are independent: a sum of one is an element of the other.
#guard xo (ad a b) (ad b a) = z
#guard ad (xo a a) b = ad z b

end ACChecks.Tests

/-! An AC symbol without equations, next to Diffie-Hellman (`issue914.spthy`). -/

theory ACFree begin
builtins: diffie-hellman
functions: add/2 [AC]
rule Gen: [ Fr(~e) ] -[ Secret(add("g" ^ ~e, "pad")) ]-> [ Out("g" ^ ~e) ]
end

#guard ACFree.sig.ac = [⟨"add", none, none⟩]

/-! Equations of AC symbols other than the recognised ones are rejected, and so is a use of the
    element destructor outside the equations. -/

/--
error: the equations of the AC symbol `f` are not those of an exclusive or (`f(f(x, y), x) = y`, `f(x, x) = e`, `f(x, e) = x` for a constant `e`) (planned for v3, design decision D14)
-/
#guard_msgs in
theory ACOnlyUnit begin
functions: f/2 [AC], e/0
equations: f(x, e) = x
end

/--
error: the destructor `unionUD` takes an element of a sum of a user-defined AC symbol; only the attacker applies it (Tamarin's deconstruction rule), rules and formulas may not use it
-/
#guard_msgs in
theory ACDestructorUsed begin
functions: add/2 [AC], unionUD/1 [destructor]
equations: unionUD(add(x, y)) = x
rule R: [ In(x) ] -> [ Out(unionUD(x)) ]
end

/--
error: an element destructor of the exclusive or `xorr` is not supported (planned for v3, design decision D14)
-/
#guard_msgs in
theory ACXorElement begin
functions: xorr/2 [AC], zeroo/0, el/1 [destructor]
equations: xorr(xorr(x, y), x) = y, xorr(x, x) = zeroo, xorr(x, zeroo) = x, el(xorr(x, y)) = x
end
