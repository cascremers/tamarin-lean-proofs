import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.IdentifierAuthentication

namespace UP_5G_Prose_authentication_protocol.noninjectiveagreement_remote_HN_UP_PRUKID_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics CorpusLarge.Prose AgreementEvents IdentifierAuthentication

theorem proof : UP_5G_Prose_authentication_protocol.noninjectiveagreement_remote_HN_UP_PRUKID_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ a _ b _ z _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases leak : Compromised m ex t
  · exact Or.inr (Or.inl leak)
  apply Or.inl
  obtain ⟨ep,he,i0,σ0,f0,rfl,args⟩ := captureData (m := m) valid "remote" "HN" "UP_PRUKID" (x := a) (y := b) (z := z) seen
  change ep ∈ [(R[26],R[26].actions[22])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  have id : Identity m σ1 σ0 := ⟨Option.some.inj (col a1 5),Option.some.inj (col a1 1),Option.some.inj (col a1 4)⟩
  have clean := quiet f0 ((f0.firingAt valid).action R[26].actions[24] (List.getElem_mem ..)) leak
  obtain ⟨_,τ,_,send,link,identifier⟩ := sender valid f1 (id.transport clean)
  have home : m.cls (fr τ "idHN") = m.cls b := (link.trans id).home.trans (Option.some.inj (col args 1))
  have sub : m.cls (fr τ "supi") = m.cls a := (link.trans id).sub.trans (Option.some.inj (col args 0))
  have payload := (dataCong m "remote" "HN" "UP_PRUKID" (identifier.trans (Option.some.inj (col a1 17)))).trans (Option.some.inj (col args 2))
  change ∃ u, ex.trace.actionOccursAt (row "Running" [m.cls b,m.cls a,m.cls (data "remote" "HN" "UP_PRUKID" z)]) u
  rw [← home,← sub,← payload]
  exact ⟨_,(send.firingAt valid).action R[21].actions[10] (List.getElem_mem ..)⟩

#tamarin_check_axioms proof
end UP_5G_Prose_authentication_protocol.noninjectiveagreement_remote_HN_UP_PRUKID_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
