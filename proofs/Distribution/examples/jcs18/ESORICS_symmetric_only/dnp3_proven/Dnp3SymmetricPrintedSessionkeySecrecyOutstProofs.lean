import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_proven.Theory
import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_proven.Dnp3SymmetricPrintedInvariant

open DY Tamarin
open Tamarin.Notation

namespace DNP3_proven

theorem sessionkey_secrecy_outst_proof : sessionkey_secrecy_outst := by
  intro tr h _ _ hnoak id uk c m i ⟨⟨⟨hnor, hnoc⟩, hnom⟩, hs⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, -, hS⟩ := act_inv hinv hs
  have hbad : ¬ (ukLabel uk).IsCorrupt trP.erase := by
    rintro (⟨r, hr⟩ | ⟨ak, r, hr⟩)
    · exact hnor ⟨r, hr⟩
    · exact hnoak ⟨ak, r, hr⟩
  rcases hS with ⟨hcI, hcl, hmI, hml⟩ | hc
  · refine ⟨fun ⟨j, hK⟩ => ?_, fun ⟨j, hK⟩ => ?_⟩
    · obtain ⟨hKi, hKc⟩ := known_corrupt hinv hK
      rw [label_trP (Bytes.wellFormed_of_invariant _ _ hKi), ← label_trP (Bytes.wellFormed_of_invariant _ _ hcI),
        hcl] at hKc
      rcases hKc with ⟨r, hr⟩ | hu
      · exact hnoc ⟨r, hr⟩
      · exact hbad hu
    · obtain ⟨hKi, hKc⟩ := known_corrupt hinv hK
      rw [label_trP (Bytes.wellFormed_of_invariant _ _ hKi), ← label_trP (Bytes.wellFormed_of_invariant _ _ hmI),
        hml] at hKc
      rcases hKc with ⟨r, hr⟩ | hu
      · exact hnom ⟨r, hr⟩
      · exact hbad hu
  · exact (hbad ((ukLabel uk).isCorrupt_mono _ _ (prefix_erase_le trP i) hc)).elim

end DNP3_proven
