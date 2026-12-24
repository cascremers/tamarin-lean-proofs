import TamarinDyLean.ProofFixture

#tamarin_proof_fixture

set_option tamarin.flags "A"

set_option tamarin.includeDir "../Inputs/include"

/*
 * `#include` as Tamarin reads it (D83), checked with `-D A` (`CheckTests`). As in TLS 1.3 with
 * extended key update, `rules.splib` is included under two exclusive conditions and has an
 * `#ifdef` of its own: Tamarin skips a false branch without nesting, so inlining the fragment
 * there would end that branch at the fragment's `#endif` and add a second copy of `Done`.
 */
theory IncludeTest
begin

builtins: hashing

#include "fragments/sig.splib"

#ifdef A & not B
#include "fragments/rules.splib"
#endif

#ifdef A & B
#include "fragments/rules.splib"
#endif

// `C` is defined in `sig.splib`.
#ifdef C
rule WithC: [ ] --[ WithC() ]-> [ ]
#endif

lemma reach:
  exists-trace
  "Ex x #i. Done(x) @ #i"

end
