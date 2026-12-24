import Distribution.examples.features.noise.Shared.NoiseIKInitiatorForwardSecrecy

namespace secrecy_2_IK.Security
open Tamarin.Semantics
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem registrationInPrefix {ex i k r σ n} (valid : Valid ex) (f : Fire ex i r σ)
    (fr : row "Fr" [cls (.fresh n)] ∈ (r.inst E σ).premises) (used : spent (ex.take k) (cls (.fresh n))) : i < k := by
  obtain ⟨j,hj,h⟩ := used
  have bound := hj
  simp only [Execution.take,List.length_take] at bound
  have hj' : j < ex.seq.length := by omega
  have original : row "Fr" [cls (.fresh n)] ∈ ex.seq[j].1.premises := by
    simpa only [Execution.take,List.getElem_take] using h
  have same := ex.fresh_consumers_unique valid (fun rr hr p hp =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp cleanFresh rr hr) p hp))
    _ f.within hj' (f.same ▸ fr) original
  omega

/-- The full execution identifies the owner of the share. Until disclosure,
its exponent has unit weight even in a prefix ending before registration. -/
theorem prefixWeight {ex k d} (valid : Valid ex) (x : M) (hon : Seen ex (honesty d) (cls (share x)))
    (quiet : ¬ Seen (ex.take k) (disclosure d) (cls (share x))) : weight (ex.take k) x = 1 := by
  classical
  obtain ⟨t,seen⟩ := hon
  obtain ⟨ep,found,τ,i,f,_,eq⟩ := Execution.fired_of_action (T := T) valid seen
  have ok := ex.valid_take valid k
  cases d
  · change ep ∈ [(R[15],R[15].actions[0])] at found
    obtain rfl := List.mem_singleton.mp found
    obtain ⟨n,value⟩ := f.sorted ⟨"key",.fresh⟩
    change F τ "key" = .fresh n at value
    have shareEq : cls (share (.fresh n)) = cls (share x) := value ▸ Option.some.inj (col eq 0)
    have fr : row "Fr" [cls (.fresh n)] ∈ (R[15].inst E τ).premises :=
      value ▸ (List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[15].premises) (n := 0) (by decide)))
    apply sameWeight x n _ shareEq
    apply decide_eq_true
    by_cases used : spent (ex.take k) (cls (.fresh n))
    · have small := inPrefix f (registrationInPrefix valid f fr used)
      exact Or.inl (Or.inl ⟨(small.allocated_iff ok cleanFresh fr _).mpr ⟨R[15].actions[0],.head _,rfl⟩,shareEq ▸ quiet⟩)
    · exact Or.inr used
  · change ep ∈ [(R[17],R[17].actions[0])] at found
    obtain rfl := List.mem_singleton.mp found
    obtain ⟨n,value⟩ := f.sorted ⟨"e",.fresh⟩
    change F τ "e" = .fresh n at value
    have shareEq : cls (share (.fresh n)) = cls (share x) := value ▸ Option.some.inj (col eq 0)
    have fr : row "Fr" [cls (.fresh n)] ∈ (R[17].inst E τ).premises :=
      value ▸ (List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[17].premises) (n := 0) (by decide)))
    apply sameWeight x n _ shareEq
    apply decide_eq_true
    by_cases used : spent (ex.take k) (cls (.fresh n))
    · have small := inPrefix f (registrationInPrefix valid f fr used)
      exact Or.inl (Or.inr ⟨(small.allocated_iff ok cleanFresh fr _).mpr ⟨R[17].actions[0],.head _,rfl⟩,shareEq ▸ quiet⟩)
    · exact Or.inr used

theorem noDisclosureInPrefix {ex i name key} (valid : Valid ex)
    (early : ¬ SeenBefore ex name key (tick i)) : ¬ Seen (ex.take i) name key := by
  rintro ⟨u,ev⟩
  obtain ⟨j,lt,rfl,lifted⟩ := observedPrefix valid ev
  exact early ⟨_,lifted,by exact_mod_cast (show j+1 < i+1 by omega)⟩

end secrecy_2_IK.Security
