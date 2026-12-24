import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.EapAuthenticators

namespace CP_5G_Prose_authentication_protocol.noninjectiveagreement_HN_remote_PLMNID_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics CorpusLarge.Prose AgreementEvents EapAuthenticators

theorem proof : CP_5G_Prose_authentication_protocol.noninjectiveagreement_HN_remote_PLMNID_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ a _ b _ z _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases leak : Compromised m ex t
  · exact Or.inr (Or.inl leak)
  apply Or.inl
  obtain ⟨ep,he,i0,σ0,f0,rfl,args⟩ := captureData (m := m) valid "HN" "remote" "PLMNID" (x := a) (y := b) (z := z) seen
  change ep ∈ [(R[38],R[38].actions[10])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[38].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[30],R[30].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  have id : Identity m σ1 σ0 := ⟨Option.some.inj (col a1 4),Option.some.inj (col a1 1),Option.some.inj (col a1 0)⟩
  have clean := quiet f0 ((f0.firingAt valid).action R[38].actions[12] (List.getElem_mem ..)) leak
  obtain ⟨_,τ,_,send,link,_,sn⟩ := response valid f1 (id.transport clean)
  have home : m.cls (fr τ "idHN") = m.cls a := (link.trans id).home.trans (Option.some.inj (col args 0))
  have sub : m.cls (fr τ "supi") = m.cls b := (link.trans id).sub.trans (Option.some.inj (col args 1))
  have payload := (dataCong m "HN" "remote" "PLMNID" (sn.trans (Option.some.inj (col a1 3)))).trans (Option.some.inj (col args 2))
  change ∃ u, ex.trace.actionOccursAt (row "Running" [m.cls b,m.cls a,m.cls (data "HN" "remote" "PLMNID" z)]) u
  rw [← home,← sub,← payload]
  exact ⟨_,(send.firingAt valid).action R[24].actions[7] (List.getElem_mem ..)⟩

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.noninjectiveagreement_HN_remote_PLMNID_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
