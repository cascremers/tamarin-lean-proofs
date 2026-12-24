import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.Theory
import External.usenix23_spdm_key_exchange_auth_unrestricted.key_exchange_auth.Variants.Auth_Sanity_Secrecy.UniqueThreadsInit
import External.usenix23_spdm_key_exchange_auth_unrestricted.key_exchange_auth.Variants.Auth_Sanity_Secrecy.UniqueThreadsResp
import Tamarin.Proofs.Restrictions

namespace spdm_kex_unrestricted
open Tamarin.Semantics

/-- The fast configuration adds exactly the two thread uniqueness restrictions.
Both follow from the protocol rules even when the restrictions are absent. -/
theorem admissible_iff_fast (tr : Trace FV PV deep.sig.equations) :
    deep.IsAdmissibleTrace tr ↔ spdm_kex.deep.IsAdmissibleTrace tr := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro ρ hρ
    have extra : spdm_kex.deep.restrictions =
        (deep.restrictions.take 3 ++ [spdm_kex.ResUniqueThreadsInit.deep,
          spdm_kex.ResUniqueThreadsResp.deep] ++ deep.restrictions.drop 3) := rfl
    rw [extra, List.mem_append, List.mem_append, List.mem_cons, List.mem_singleton] at hρ
    rcases hρ with ((pre | rfl | rfl) | post)
    · exact h.2 ρ (List.mem_of_mem_take pre)
    · exact UniqueThreadsInit.proof tr h
    · exact UniqueThreadsResp.proof tr h
    · exact h.2 ρ (List.mem_of_mem_drop post)
  · intro h
    have sub : deep.restrictions.Sublist spdm_kex.deep.restrictions := by
      restrictions_sublist
    exact ⟨h.1, fun ρ hρ => h.2 ρ (sub.subset hρ)⟩

/-- Reuse either a universal proof or its existential witness on the same trace. -/
theorem of_fast {L : Lemma} (h : Holds FV PV spdm_kex.deep L) : Holds FV PV deep L := by
  unfold Holds at h ⊢
  cases q : L.traceQuantifier <;> rw [q] at h
  · exact fun tr adm => h tr ((admissible_iff_fast tr).mp adm)
  · obtain ⟨tr, adm, sat⟩ := h
    exact ⟨tr, (admissible_iff_fast tr).mpr adm, sat⟩

end spdm_kex_unrestricted
