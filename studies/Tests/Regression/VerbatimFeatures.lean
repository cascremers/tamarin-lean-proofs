import TamarinDyLean.ProofFixture

#tamarin_proof_fixture

/*
   A theory that uses Tamarin's spelling wherever the DSL's differs (verbatim spthy, D305).
   Written verbatim below `import TamarinDyLean` and `open Tamarin.DSL`, it must elaborate
   to the same declarations as the converter's output (tests/test_verbatim.py).
   It is a test of the syntax; it models no protocol.
*/
// A line comment before the theory.

theory VerbatimFeatures

/* A comment between the name and `begin`. */

begin

builtins: hashing, diffie-hellman,

functions: f/1, pk/1, senc/3, sdec/2, date/1, 5f/1,   // `date(` and `5f` clash with Lean
equations: sdec(senc(m, k, r), k) = m, f(<x.1, x.2>) = x.1   // `senc`, `sdec`: renamed (D72)

macros: Twice(x) = <x, x>

predicates: Same(x, y) <=> x = y

text{* A formal comment: dropped. *}

heuristic: s

#define WITH_SETUP

#ifdef WITH_SETUP
rule Setup [color=#ffffff]:
	[ Fr(~ltk), Fr(at:fresh) ]		// tabs, a sorted variable, Lean's keyword `at`
  --[ Setup($A), Key(pk(~ltk)) ]->
	[ !Ltk($A, ~ltk), ! Pk ($A, pk(~ltk)), Out (pk(~ltk)), ]
#else
rule Setup: [ ] --> [ ]
#endif

rule Send:
  let fun = h(<'1', ~n>)      // a `let`, and Lean's keyword `fun` as a name
      gx = 'g' ^ ~x
  in
  [ Fr(~n), Fr(~x), !Pk($A, pkA), St($A) ]
  --[ Sent($A, ~n), _restrict(not ($A = 'server')), Eq(fun, fun) ]->
  [ Out(<<'hello', $A>, senc(<fun, gx>, pkA, ~n)>), Out(<date(~n), <5f(~n), Twice(~n)>>),
    Out(< 'a', 'b' >) ]

rule Start:
  [ In(x), Bar('a')[no_precomp,-] ]
  --[ Start(x) ]->
  [ St('a') ]

rule Recv:
  [ In(<<'hello', A>, c>), !Ltk(A, ltk) ]
  --[ Received(A, sdec(c, ltk)), Done() ]->
  [ ]

tactic: example
prio:
    regex ".*Ltk.*"

axiom Equal: "All x y #i. Eq(x, y) @ i ==> x = y"

restriction OneSetup: "All A #i #j. Setup(A) @ i & Setup(A) @ j ==> #i = j"

lemma Exec [reuse, heuristic=S]:
  exists-trace
  " Ex A n #i #j.Sent(A, n) @ #i // the dot before `Sent` needs no space
    & Received(A, n) @ #j & not (A = 'server') & T & not F "
simplify
solve( !Ltk( $A, ~ltk ) ▶₁ #j )
  case Setup
  SOLVED // trace found
qed

lemma Secret [output=[spthy]]:
  "All A k #i. Key(k) @ i & Setup(A) @ i ==> not (Ex #j. K(k) @ #j) | Same(k, k) | (Ex #r. Done() @ r)"

end
