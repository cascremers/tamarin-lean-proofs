/-
  Tests of the environment's recipes in diff mode (`TamarinDyLean/Diff/Recipe.lean`) for the
  symbols that `main` added: destructors (D135; the environment has no construction rule for
  them, D105), a user-defined exclusive or and a user-defined AC symbol with an element
  destructor (D154, D155; their deconstructions, D106). The theory is a bi-system with these
  symbols, so it also tests that the DSL generates such a theory's two sides.
-/
import TamarinDyLean.ProofFixture

#tamarin_proof_fixture

theory DiffRecipes begin
functions: h/1, xorr/2 [AC], zeroo/0, add/2 [AC], unionUD/1 [destructor], senc/2,
  sdec/2 [destructor]
equations: xorr(xorr(x, y), x) = y, xorr(x, x) = zeroo, xorr(x, zeroo) = x,
  unionUD(add(x, y)) = x, sdec(senc(x, k), k) = x
rule R: [ Fr(~a), Fr(~b) ] --> [ Out(diff(xorr(~a, ~b), add(~a, ~b))) ]
end

namespace DiffRecipes.Tests

open DY Tamarin Tamarin.Diff
open Tamarin.Notation

def a : Bytes := freshValue 1
def b : Bytes := freshValue 2
def c : Bytes := freshValue 3

/-- What the environment has seen (its view): `out 0` to `out 4`. -/
def fr : List Bytes := [xorr(a, b), add(a, b), senc(a, b), b, c]

def ev (ρ : Recipe) : Option Bytes := ρ.eval sig fr

-- The bi-system's two sides exist, with the shared signature.
#guard left.rules.length = 1 ∧ right.rules.length = 1
#guard sig.ac = [⟨"xorr", some "zeroo", none⟩, ⟨"add", none, some "unionUD"⟩]

-- A destructor (D135, D105): no construction; its deconstruction applies where the equation
-- rewrites at the root.
#guard ev (.app "sdec" [.out 2, .out 3]) = none
#guard ev (.destr "sdec" [.out 2, .out 3]) = some a
#guard ev (.destr "sdec" [.out 2, .out 4]) = none
#guard ev (.app "senc" [.out 3, .out 4]) = some senc(b, c)

-- The element destructor of `add`: neither a construction nor an equation's deconstruction;
-- the environment takes an element of an `add`-sum by its step `elem ρ`, which joins the element
-- that the side chooses to its view (D155, D106, D291): `elems` are the candidates.
#guard ev (.app "unionUD" [.out 1]) = none
#guard ev (.destr "unionUD" [.out 1]) = none
#guard (elems sig add(a, b)).length = 2 ∧ a ∈ elems sig add(a, b) ∧ b ∈ elems sig add(a, b)
-- `xorr` has no element destructor, and a value that is not a sum has no elements.
#guard elems sig xorr(a, b) = []
#guard elems sig b = []

-- The user-defined exclusive or: a construction always applies (and cancels); its
-- deconstruction applies iff the first argument is a sum that shares an element with the
-- second (as `d_xor`, D106).
#guard ev (.app "xorr" [.out 0, .out 3]) = some a
#guard ev (.app "xorr" [.out 0, .out 4]) = some xorr(xorr(a, b), c)
#guard ev (.destr "xorr" [.out 0, .out 3]) = some a
#guard ev (.destr "xorr" [.out 0, .out 4]) = none
#guard ev (.destr "xorr" [.out 3, .out 0]) = none
-- `add` has no deconstruction of its own.
#guard ev (.destr "add" [.out 1, .out 3]) = none
#guard ev (.app "add" [.out 1, .out 3]) = some add(add(a, b), b)

end DiffRecipes.Tests
