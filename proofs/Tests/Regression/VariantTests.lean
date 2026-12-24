/-
  Tests of explicit rule variants (design document §14, item 35).

  Tamarin's solver uses a rule's explicit variants in place of the rule, each as a rule modulo
  AC whose instances are in normal form. The DSL makes each variant a rule of the theory, with
  the guard `normal [ … ]`: building each listed application rewrites nothing at its root
  (`Signature.rootNormal`: the normalising constructor gives the term as written, modulo AC).
-/
import TamarinDyLean.ProofFixture

#tamarin_proof_fixture

theory VariantChecks begin
builtins: symmetric-encryption
rule Key: [ Fr(~k) ] -> [ !Key(~k), Out(~k) ]
rule Dec: [ In(x), !Key(k) ] -> [ Out(sdec(x, k)) ]
  variants
  rule Dec___VARIANT_1: [ In(«x.2»), !Key(«k.1») ] -[ StuckOn(«x.2») ]-> [ Out(sdec(«x.2», «k.1»)) ],
  rule Dec___VARIANT_2: [ In(senc(«z.2», «k.1»)), !Key(«k.1») ] -[ Decrypted(«z.2») ]-> [ Out(«z.2») ]
-- A variant may share its name with another rule: its Lean name is primed.
rule Dec___VARIANT_1: [ ] -[ Other() ]-> [ ]
end

theory VariantDH begin
builtins: diffie-hellman, xor, multiset, hashing
rule R: [ In(x) ] -[ A(x) ]-> [ Out(x) ]
end

-- User-defined AC symbols (D293): an exclusive or `xorr` (with its unit `zeroo`) and a free AC
-- symbol `madd`; their applications are normal modulo AC as written, in any order of arguments.
theory VariantUserAC begin
functions: xorr/2 [AC], zeroo/0, madd/2 [AC], h/1
equations: xorr(xorr(x, y), x) = y, xorr(x, x) = zeroo, xorr(x, zeroo) = x
rule R: [ In(x), In(k) ] -[ A(xorr(x, k)) ]-> [ ]
end

-- Bilinear pairing without `diffie-hellman` among the builtins (D293): it brings Diffie-Hellman,
-- so `inv`, `exp` and `mult` are guarded, and so are `pmult` and `em`.
theory VariantBPOnly begin
builtins: bilinear-pairing
rule E: [ In(x), In(y) ] -[ A(inv(x), pmult(x, y), em(x, y), x ^ y) ]-> [ ]
  variants
  rule E___VARIANT_1: [ In(«x.3»), In(«y.3») ]
    -[ A(inv(«x.3»), pmult(«x.3», «y.3»), em(«x.3», «y.3»), «x.3» ^ «y.3»), V(«x.3») ]-> [ ]
end

namespace VariantChecks.Tests

open DY Tamarin
open Tamarin.Notation

def a : Bytes := freshValue 1
def k : Bytes := freshValue 2

-- The variants are the theory's rules; the rule `Dec` itself is not.
#guard rules.map (·.name) = ["Key", "Dec___VARIANT_1'", "Dec___VARIANT_2", "Dec___VARIANT_1"]
#guard ruleInfo = [("Key", false), ("Dec___VARIANT_1'", true), ("Dec___VARIANT_2", false),
  ("Dec___VARIANT_1", false)]
-- `msr` prints the rule with its variants, under their Tamarin names, as Tamarin does.
#guard (msr.splitOn " variants\nrule Dec___VARIANT_1:" |>.length) == 2
#guard semanticsFragment = "out: explicit rule variants"

-- The first variant's guard: `sdec(x.2, k.1)` does not decrypt.
#guard sig.normalApps [("sdec", [h(a), k])]
#guard sig.normalApps [("sdec", [a, k])]
#guard !sig.normalApps [("sdec", [senc(a, k), k])]
#guard sig.normalApps [("sdec", [senc(a, k), a])]
-- Constructors never rewrite.
#guard sig.normalApps [("senc", [a, k]), ("pair", [a, k])]

end VariantChecks.Tests

namespace VariantDH.Tests

open DY Tamarin
open Tamarin.Notation

def a : Bytes := freshValue 1
def b : Bytes := freshValue 2
def c : Bytes := freshValue 3
def g : Bytes := pub "g"

-- Diffie-Hellman: Tamarin's normal forms modulo AC of products, inverses and powers.
#guard sig.rootNormal "mult" [a, b]
#guard sig.rootNormal "mult" [a, a]
#guard sig.rootNormal "mult" [mult(a, b), c]
#guard sig.rootNormal "mult" [a, inv(b)]
#guard sig.rootNormal "mult" [a, inv(mult(b, c))]
#guard !sig.rootNormal "mult" [a, inv(a)]
#guard !sig.rootNormal "mult" [inv(a), inv(b)]
#guard !sig.rootNormal "mult" [a, inv(mult(a, b))]
#guard !sig.rootNormal "mult" [a, one()]
#guard sig.rootNormal "inv" [a]
#guard sig.rootNormal "inv" [mult(a, b)]
#guard !sig.rootNormal "inv" [inv(a)]
#guard !sig.rootNormal "inv" [one()]
#guard sig.rootNormal "exp" [g, a]
#guard sig.rootNormal "exp" [g, mult(a, b)]
#guard !sig.rootNormal "exp" [g ^ₜ a, b]
#guard !sig.rootNormal "exp" [g, one()]
#guard !sig.rootNormal "exp" [DH_neutral(), a]
-- Exclusive or: no `zero`, no element twice.
#guard sig.rootNormal "xor" [a, b]
#guard sig.rootNormal "xor" [xor(a, b), c]
#guard !sig.rootNormal "xor" [a, a]
#guard !sig.rootNormal "xor" [xor(a, b), a]
#guard !sig.rootNormal "xor" [a, zero()]
-- Multiset union: only associative and commutative, never rewritten.
#guard sig.rootNormal "union" [a, b]
#guard sig.rootNormal "union" [union(a, b), a]
-- A symbol without equations.
#guard sig.rootNormal "h" [a]

end VariantDH.Tests

namespace VariantUserAC.Tests

open DY Tamarin
open Tamarin.Notation

def a : Bytes := pub "a"
def b : Bytes := pub "b"
def c : Bytes := pub "c"

-- A user exclusive or (D293): normal in either order of its arguments (Tamarin's `xorr('b', 'a')`
-- is `xorr('a', 'b')` modulo AC, review finding 3a); not normal with a repeated element or the unit.
#guard sig.rootNormal "xorr" [a, b]
#guard sig.rootNormal "xorr" [b, a]
#guard sig.rootNormal "xorr" [Tamarin.app sig "xorr" [c, a], b]
#guard sig.rootNormal "xorr" [b, Tamarin.app sig "xorr" [c, a]]
#guard !sig.rootNormal "xorr" [a, a]
#guard !sig.rootNormal "xorr" [Tamarin.app sig "xorr" [a, b], a]
#guard !sig.rootNormal "xorr" [b, Tamarin.app sig "zeroo" []]
-- A free AC symbol: every application is normal, a repeated element included.
#guard sig.rootNormal "madd" [b, a]
#guard sig.rootNormal "madd" [a, a]
#guard sig.rootNormal "madd" [Tamarin.app sig "madd" [c, b], a]

end VariantUserAC.Tests

namespace VariantBPOnly.Tests

open DY Tamarin
open Tamarin.Notation

def a : Bytes := freshValue 1
def b : Bytes := freshValue 2
def p : Bytes := pub "P"
def q : Bytes := pub "Q"

-- The variant's guard lists `inv`, `pmult`, `em` and `exp` (`bilinear-pairing` brings
-- Diffie-Hellman; review finding 3b).
#guard ruleInfo = [("E___VARIANT_1", true)]
#guard E___VARIANT_1.normal.length = 4
-- Diffie-Hellman with `bilinear-pairing` only.
#guard sig.rootNormal "inv" [a]
#guard !sig.rootNormal "inv" [inv(a)]
#guard !sig.rootNormal "exp" [p, one()]
-- Point multiplication: neither the scalar `one` nor a point that is itself a multiple.
#guard sig.rootNormal "pmult" [a, p]
#guard sig.rootNormal "pmult" [mult(a, b), p]
#guard !sig.rootNormal "pmult" [one(), p]
#guard !sig.rootNormal "pmult" [a, Tamarin.app sig "pmult" [b, p]]
-- The pairing is commutative: normal in either order, unless an argument is a multiple.
#guard sig.rootNormal "em" [p, q]
#guard sig.rootNormal "em" [q, p]
#guard sig.rootNormal "em" [p, p]
#guard !sig.rootNormal "em" [p, Tamarin.app sig "pmult" [a, q]]
#guard !sig.rootNormal "em" [Tamarin.app sig "pmult" [a, q], p]

end VariantBPOnly.Tests
