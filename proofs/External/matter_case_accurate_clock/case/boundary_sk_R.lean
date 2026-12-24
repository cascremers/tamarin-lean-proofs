import External.matter_case_accurate_clock.case.SessionKeyOrigin
import External.matter_case_accurate_clock.case.forward_secrecy_sk_R

namespace MatterCASE.boundary_sk_R
open Tamarin.Semantics Ephemeral FabricKeys SigningKeys EphemeralDH
open scoped Classical

theorem proof : MatterCASE.boundary_sk_R := by
  intro tr adm θ sorted first h₁ second h₂ fid hf pi hi pr hr secret hs t seen
  have forward := forward_secrecy_sk_R.proof tr adm θ sorted first h₁ second h₂ fid hf pi hi pr hr secret hs t
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases hidden : ¬ ∃ u, ex.trace.actionOccursAt (row "K" [cls secret]) u
  · exact Or.inl hidden
  obtain ⟨u,known⟩ := Classical.not_not.mp hidden
  right
  constructor
  · obtain ⟨ep,he,σ,i,fire,_,same⟩ := Execution.fired_of_action valid
      (f := row "SK_R" [cls first,cls second,cls fid,cls pi,cls pr,cls secret]) seen
    change ep ∈ [(R[10],R[10].actions[4])] at he
    obtain rfl := List.mem_singleton.mp he
    have key : cls (R[10].actions[4].args[5].inst σ) = cls secret := Option.some.inj (col same 5)
    rw [← key] at known
    exact SessionKeyOrigin.fabricLeak valid fire R[10].premises[2] (List.getElem_mem ..) rfl
      (fid := cls fid) (ipk := v σ "ipk") (col same 2) rfl known
  · by_cases leaked : ∃ l, ex.trace.actionOccursAt (row "Leak_NOsK" [cls second]) l ∧ l < t
    · exact Or.inl leaked
    by_cases ci : Clean ex (cls pi)
    · by_cases cr : Clean ex (cls pr)
      · exact False.elim (forward ⟨seen,leaked,ci,cr⟩ ⟨u,known⟩)
      · exact Or.inr (Or.inr (Classical.not_not.mp cr))
    · exact Or.inr (Or.inl (Classical.not_not.mp ci))

#tamarin_check_axioms proof
end MatterCASE.boundary_sk_R
