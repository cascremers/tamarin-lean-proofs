/-
  Tests of destructors (design document §14, item 34): the attribute `[destructor]` and the
  builtins `dest-pairing`, `dest-symmetric-encryption`, `dest-asymmetric-encryption` and
  `dest-signing`.

  In Tamarin's multiset rewriting (not SAPIC), a destructor differs from other symbols only in
  the attacker: it has no construction rule `c_f`, only the deconstruction rules of the
  equations (`Theory/Tools/IntruderRules.hs`). So the attacker applies a destructor only where
  an equation rewrites the application (`Signature.canApply`), and protocol rules apply it as
  any other symbol: an application that does not reduce stays a term, as in Tamarin, whose rule
  variants keep `sdec(x, k)` for an `x` that is no encryption under `k`.
-/
import TamarinDyLean.ProofFixture

#tamarin_proof_fixture

theory DestructorChecks begin
builtins: hashing, dest-pairing, dest-symmetric-encryption, dest-asymmetric-encryption,
  dest-signing
functions: absent/1 [destructor], d/1 [destructor], c/1, e/1 [private, destructor]
equations: d(c(x)) = x
rule R: [ In(x), In(k) ] -[ A(sdec(x, k), fst(x), adec(x, k), verify(x, k, k), absent(x), d(x)) ]->
  [ Out(sdec(x, k)) ]
end

/- The attribute `[destructor]` on the predefined `fst` and `snd` has no effect: Tamarin keeps
   them as they are (`function`, `Theory/Text/Parser/Signature.hs`); only `dest-pairing` makes
   them destructors. -/
theory DestructorPairsIgnored begin
functions: fst/1 [destructor], snd/1 [destructor], pair/2
rule R: [ In(⟨x, y⟩) ] -[ A(fst(⟨x, y⟩)) ]-> [ ]
end

/- A destructor whose equation takes apart a reducible symbol (`c`, the root of the second
   equation) is outside the semantics fragment (D239). -/
theory DestructorOverReducible begin
functions: d/1 [destructor], c/1, g/1
equations: d(c(x)) = x, c(g(y)) = y
end

namespace DestructorChecks.Tests

open DY Tamarin
open Tamarin.Notation

def a : Bytes := freshValue 1
def b : Bytes := freshValue 2
def k : Bytes := freshValue 3
def k' : Bytes := freshValue 4

-- The signature: the builtins' destructors and the user's, printed as Tamarin prints them.
#guard sig.destructors = ["fst", "snd", "sdec", "adec", "verify", "absent", "d", "e"]
#guard (sig.spthy.splitOn "absent/1[destructor]" |>.length) == 2
#guard (sig.spthy.splitOn "e/1[private,destructor]" |>.length) == 2
#guard (sig.spthy.splitOn "sdec/2[destructor]" |>.length) == 2
#guard (sig.spthy.splitOn "senc/2," |>.length) == 2
#guard DestructorPairsIgnored.sig.destructors = []

-- The theory is in the fragment of the proof against the semantics (design document §15.1,
-- D239): the equations of its destructors take apart constructors.
#guard semanticsFragment = "in (0 of 0 lemmas)"
-- A destructor over a reducible symbol is not.
#guard DestructorOverReducible.semanticsFragment =
  "out: destructors over reducible symbols or with undeclared symbols in equations"

-- The book's attacker (D238): no construction rule for a destructor, but the deconstruction
-- rule `[ !K(p1), …, !K(pn) ]-->[ !K(r) ]` of each equation `f(p1, …, pn) = r` of a public
-- destructor `f`; none for the private `e`, nor for `absent`, which has no equation.
#guard ((Tamarin.Semantics.messageDeductionRules sig).map (·.name)).filter (·.startsWith "App_") =
  ["App_pair", "App_h", "App_senc", "App_aenc", "App_pk", "App_sign", "App_true", "App_c"]
#guard ((Tamarin.Semantics.messageDeductionRules sig).map (·.name)).filter (·.startsWith "Dest_") =
  ["Dest_fst", "Dest_snd", "Dest_sdec", "Dest_adec", "Dest_verify", "Dest_d"]
#guard (Tamarin.Semantics.destKRules sig).map (·.premises.length) = [1, 1, 2, 2, 3, 1]

-- Constructors: the attacker may apply them to any values.
#guard sig.canApply "senc" [a, k]
#guard sig.canApply "aenc" [a, pk(k)]
#guard sig.canApply "sign" [a, k]
#guard sig.canApply "pk" [k]
#guard sig.canApply "h" [a]
#guard sig.canApply "pair" [a, b]
#guard sig.canApply "c" [a]
#guard sig.canApply "true" []

-- `dest-symmetric-encryption`: `sdec` only where it decrypts.
#guard sig.canApply "sdec" [senc(a, k), k]
#guard !sig.canApply "sdec" [senc(a, k), k']
#guard !sig.canApply "sdec" [h(a), k]
-- `dest-asymmetric-encryption`: `adec` only where it decrypts.
#guard sig.canApply "adec" [aenc(a, pk(k)), k]
#guard !sig.canApply "adec" [aenc(a, pk(k)), k']
#guard !sig.canApply "adec" [aenc(a, k), k]
-- `dest-signing`: `verify` only where the signature verifies (it then gives `true`).
#guard sig.canApply "verify" [sign(a, k), a, pk(k)]
#guard app sig "verify" [sign(a, k), a, pk(k)] = true()
#guard !sig.canApply "verify" [sign(a, k), b, pk(k)]
#guard !sig.canApply "verify" [sign(a, k), a, pk(k')]
-- `dest-pairing`: `fst` and `snd` only on pairs.
#guard sig.canApply "fst" [⟪a, b⟫]
#guard sig.canApply "snd" [⟪a, b⟫]
#guard !sig.canApply "fst" [h(a)]
#guard !sig.canApply "snd" [a]
-- User destructors: `d` only where its equation applies, `absent` (no equation) never, and
-- the private `e` never.
#guard sig.canApply "d" [c(a)]
#guard !sig.canApply "d" [a]
#guard !sig.canApply "absent" [a]
#guard !sig.canApply "e" [a]

-- Protocol rules apply destructors as any other symbol: an application that does not
-- reduce is a term (Tamarin's trivial rule variant), and one that does is its reduct.
#guard app sig "sdec" [h(a), k] = node "sdec" [h(a), k]
#guard app sig "sdec" [senc(a, k), k] = a
#guard app sig "absent" [a] = node "absent" [a]
#guard app sig "fst" [h(a)] = node "fst" [h(a)]

/-- The attacker's applications: `Signature.canApply`, which is `isPublic` without
    destructors. -/
example : DestructorPairsIgnored.sig.canApply "fst" [a] = true := by
  rw [Semantics.Signature.canApply_of_nil (by decide)]; decide

end DestructorChecks.Tests
