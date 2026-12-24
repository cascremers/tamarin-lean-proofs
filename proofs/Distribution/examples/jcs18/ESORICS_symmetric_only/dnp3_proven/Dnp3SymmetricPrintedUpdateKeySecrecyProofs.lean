import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_proven.Theory
import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_proven.Dnp3SymmetricPrintedInvariant

open DY Tamarin
open Tamarin.Notation

namespace DNP3_proven

theorem update_key_secrecy_proof : update_key_secrecy := by
  intro tr h _ _ hnoak id uk i ⟨hnor, hnew⟩ ⟨j, hK⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, -, hI, hL⟩ := act_inv hinv hnew
  obtain ⟨hKi, hKc⟩ := known_corrupt hinv hK
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hKi), ← label_trP (Bytes.wellFormed_of_invariant _ _ hI),
    hL] at hKc
  rcases hKc with ⟨r, hr⟩ | ⟨ak, r, hr⟩
  · exact hnor ⟨r, hr⟩
  · exact hnoak ⟨ak, r, hr⟩

end DNP3_proven
