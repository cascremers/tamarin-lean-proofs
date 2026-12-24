import Generated.Correspondence.Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.Theory
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.ACXorAKAFixOrigins

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka_fix»

/-- **`sqn_ue_unique`**: a `Use` adds a non-empty `dif` to the UE's counter, which never decreases
    along its one chain, so two `Use` of one counter value are one step. -/
theorem sqn_ue_unique_semantics :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep sqn_ue_unique.deep := by
  apply sqn_ue_unique.semantics_iff.2
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr hlin _ supi HN X i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  have hl := (linear_build hd es).1 hlin
  have key : ∀ i j, i < j → ActionAt (build es) i (.user (Action.Sqn_UE_Use supi HN X)) →
      ActionAt (build es) j (.user (Action.Sqn_UE_Use supi HN X)) → False := by
    intro i j hij hi hj
    obtain ⟨ai, _, _, _, _, _, hoi, _, _, ⟨ri', ci', hci⟩, _, hnoi⟩ := ue_use hes hd hi
    obtain ⟨aj, HNj, Sj, rootj, countj, hcj, hoj, haj, hszj, _, ⟨rj, hevj⟩, _⟩ := ue_use hes hd hj
    rcases Nat.lt_or_ge aj (i + 2) with hlt | hge
    · obtain ⟨-, e1, c1, hc1, ho1, hc1le⟩ := ue_main hes hl (i + 2) hci aj hlt haj
      have he1 := consumes_unique hl hc1 hcj
      rw [he1] at ho1
      have hc1j := outUE_unique ho1 hoj
      have hj1 : j ≠ i + 1 := fun h => hnoi j rj (by omega) (by omega) hevj
      have hj2 : j ≠ i + 2 := fun h => hnoi j rj (by omega) (by omega) hevj
      omega
    · rcases Nat.lt_or_eq_of_le hge with hlt | heq
      · obtain ⟨hsz, -⟩ := ue_main hes hl aj haj (i + 2) hlt hci
        omega
      · subst heq
        rw [hci] at haj
        simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.Sqn_UE.injEq] at haj
        obtain ⟨-, -, rfl, -, -⟩ := haj
        omega
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (key i j h hi hj).elim
  · exact h
  · exact (key j i h hj hi).elim

theorem sqn_ue_unique_proof : sqn_ue_unique :=
  sqn_ue_unique.semantics_iff.1 sqn_ue_unique_semantics

end «5G_aka_fix»
