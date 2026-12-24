import External.matter_case_accurate_clock.case.boundary_auth_I_R

namespace MatterCASE.auth_I_R_leak_after_expiry_harmless
open Tamarin.Semantics

theorem proof : MatterCASE.auth_I_R_leak_after_expiry_harmless := by
  intro tr adm θ sorted node hn peer hp fid hf pi hi pr hr rand h₄ hash h₅ i events
  rcases boundary_auth_I_R.proof tr adm θ sorted node hn peer hp fid hf pi hi pr hr rand h₄ hash h₅ i events.1 with
    safe | ⟨fabric, ⟨k, leak, ki⟩ | eph⟩
  · exact Or.inl safe
  · obtain ⟨e, expired, ek⟩ := events.2 k leak
    have used := Theory.coaction_prefix adm.1 "Commit_I" "UseValid" 2 (by decide +kernel) events.1
    have clock := adm.2 MatterCASE.peer_not_expired.deep
      (List.getElem_mem (l := MatterCASE.deep.restrictions) (n := 3) (by decide)) θ sorted
    have ie := clock node hn peer hp e i ⟨expired, used⟩
    exact False.elim (Rat.lt_irrefl (Std.lt_trans ie (Std.lt_trans ek ki)))
  · exact Or.inr ⟨fabric, eph⟩

#tamarin_check_axioms proof
end MatterCASE.auth_I_R_leak_after_expiry_harmless
