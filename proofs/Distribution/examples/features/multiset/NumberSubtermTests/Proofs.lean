import Distribution.examples.features.multiset.NumberSubtermTests.Theory
import Distribution.examples.csf23_subterms.ParserTests.Proofs

/- These files have identical rule and formula data under two theory names.
Lean checks each transfer against the second theory's own proposition. -/
namespace NumberSubtermTests

theorem nat_chain : SnatChain := ParserTests.Model.nat_chain
theorem nat_antisymm : antiCharlie := ParserTests.Model.nat_antisymm
theorem pair_below : SnegRecurse := ParserTests.Model.pair_below
theorem pair_chain : Sneg := ParserTests.Model.pair_chain
theorem hash_below : arityOneDeduction := ParserTests.Model.hash_below
theorem self_subterm : testEqual := ParserTests.Model.self_subterm
theorem no_cycle : Schain := ParserTests.Model.no_cycle
theorem no_larger_pair : SRecurse := ParserTests.Model.no_larger_pair
theorem public_atom : Sinvalid := ParserTests.Model.public_atom

theorem bag_below : SnegACRecurse := ParserTests.Model.bag_below
theorem no_larger_bag : SACRecurse := ParserTests.Model.no_larger_bag

end NumberSubtermTests
