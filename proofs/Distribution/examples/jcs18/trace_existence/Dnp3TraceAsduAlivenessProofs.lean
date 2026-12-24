import Distribution.examples.jcs18.trace_existence.Theory
import Distribution.examples.jcs18.trace_existence.Dnp3MixedAsdu

open DY Tamarin
open Tamarin.Notation

namespace DNP3AsymmTraceExists

theorem asdu_aliveness_proof : asdu_aliveness := by
  intro tr h _ hres ⟨⟨noAK,noOP⟩,_⟩ linkid ar mode dir i ⟨hcond, hA⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, -, cdsk, mdsk, uk, meth, keys, hmem, k, ⟨jk, hjk⟩, -, -, hcase⟩ := act_inv hinv hA
  have hU := hcond cdsk mdsk uk meth keys ⟨ri, hri, hmem⟩
  rw [Trace.erase_prefix] at hjk
  have huk := hU.1.1 uk jk (actionAt_prefix hjk).2
  have he := prefix_erase_le trP i
  rcases hcase with hbad | ⟨-, c, u, m, l0, a, o, rfl, hpa, -, hlm, l', u', a', o'', ⟨js, hjs⟩, hlm', hpa'⟩
  · exact (sessionUncompromised noAK noOP huk hU.1.2 hU.2 hbad).elim
  obtain ⟨a1, u1, o1, o1', p1, p2, ho1⟩ := hlm
  obtain ⟨a2, u2, o2, o2', q1, q2, ho2⟩ := hlm'
  obtain rfl := link_eq hres (pairing_later he p1) (pairing_later he p2) ho1
  obtain rfl := link_eq hres (pairing_later he q1) (pairing_later he q2) ho2
  obtain ⟨_,rfl,_⟩ := pairing_fun hinv (pairing_later he hpa) (pairing_later he hpa')
  rw [Trace.erase_prefix] at hjs
  exact ⟨js, (actionAt_prefix hjs).2, (actionAt_prefix hjs).1⟩

end DNP3AsymmTraceExists
