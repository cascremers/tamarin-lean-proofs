import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_proven.Theory
import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_proven.Dnp3SymmetricPrintedInvariant

open DY Tamarin
open Tamarin.Notation

namespace DNP3_proven

theorem sessionkeys_sourced_proof : sessionkeys_sourced := by
  intro tr h _ hres hnoak linkid uk c m i ⟨hnor, hs⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, -, -, hS⟩ := act_inv hinv hs
  rcases hS with hc | ⟨l', a, u, o, o', m', ⟨j, hj⟩, h1, h2, ho⟩
  · exact (uk_not_corrupt hnoak hnor hc).elim
  · have he := prefix_erase_le trP i
    obtain rfl := link_eq hres (pairing_later he h1) (pairing_later he h2) ho
    rw [Trace.erase_prefix] at hj
    exact ⟨j, m', (actionAt_prefix hj).1, (actionAt_prefix hj).2⟩

end DNP3_proven
