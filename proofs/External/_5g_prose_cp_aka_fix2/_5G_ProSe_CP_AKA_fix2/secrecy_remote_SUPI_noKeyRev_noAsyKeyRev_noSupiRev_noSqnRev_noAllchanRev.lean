import External.Shared.ProSeAKA.SubscriberIdentifier

namespace CP_5G_Prose_authentication_protocol.secrecy_remote_SUPI_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics CorpusLarge.Prose Derivation PrivateIdentifiers
private abbrev m := Variant.cp
private abbrev R := m.theory.rules
private abbrev E := m.equations
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : CP_5G_Prose_authentication_protocol.secrecy_remote_SUPI_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ who _ x _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases channel : NoChannelLeak m ex
  · by_cases key : TaggedCompromise m ex "skHN" t
    · exact Or.inr (Or.inr (Or.inl key))
    by_cases sub : TaggedCompromise m ex "supi" t
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl sub)))))
    apply Or.inl
    rintro ⟨u,known⟩
    obtain ⟨ep,he,i0,σ0,f0,rfl,same⟩ := captureSecret (m := m) valid "remote" "supi" (who := who) (x := x) seen
    change ep ∈ [(R[36],R[36].actions[7])] at he
    obtain rfl := List.mem_singleton.mp he
    have record : Record m ex σ0 := by
      obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[36].premises[0] (List.getElem_mem ..)
      change ep ∈ [(R[34],R[34].conclusions[0])] at he
      obtain rfl := List.mem_singleton.mp he
      have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
      obtain ⟨ep,he,σ2,i2,lt2,f2,eq2⟩ := f1.origin valid R[34].premises[0] (List.getElem_mem ..)
      change ep ∈ [(R[24],R[24].conclusions[0])] at he
      obtain rfl := List.mem_singleton.mp he
      have a2 := congrArg (fun f : GFact FV PV E => f.args) eq2
      obtain ⟨j,θ,reg,fields⟩ := clientRecord (m := m) valid f2
      refine ⟨j,θ,reg,fields.trans ?_⟩
      exact ⟨(Option.some.inj (col a2 5)).trans (Option.some.inj (col a1 5)),(Option.some.inj (col a2 0)).trans (Option.some.inj (col a1 0)),(Option.some.inj (col a2 4)).trans (Option.some.inj (col a1 4))⟩
    have id : m.cls (fr σ0 "supi") = m.cls x := Option.some.inj same
    change ex.trace.actionOccursAt (row "K" [m.cls x]) u at known
    rw [← id] at known
    exact subscriberPrivate (m := m) (ex := ex) (σ := σ0) valid record ((f0.firingAt valid).action R[36].actions[24] (List.getElem_mem ..))
      ((f0.firingAt valid).action R[36].actions[26] (List.getElem_mem ..)) key sub channel known
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.not_not.mp channel))))))

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.secrecy_remote_SUPI_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
