import External.matter_case_accurate_clock.case.SigmaShares
import External.matter_case_accurate_clock.case.forward_secrecy_SS_R

namespace MatterCASE.boundary_SS_R
open Tamarin.Semantics Ephemeral FabricKeys SigningKeys Signatures EphemeralDH
open scoped Classical

theorem proof : MatterCASE.boundary_SS_R := by
  intro tr adm θ sorted first h₁ second h₂ fid hf pi hi pr hr secret hs t seen
  have forward := forward_secrecy_SS_R.proof tr adm θ sorted first h₁ second h₂ fid hf pi hi pr hr secret hs t
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases hidden : ¬ ∃ u, ex.trace.actionOccursAt (row "K" [cls secret]) u
  · exact Or.inl hidden
  obtain ⟨u,known⟩ := Classical.not_not.mp hidden
  by_cases ci : Clean ex (cls pi)
  case neg => exact Or.inr (Or.inl (Classical.not_not.mp ci))
  by_cases cr : Clean ex (cls pr)
  case neg => exact Or.inr (Or.inr (Or.inl (Classical.not_not.mp cr)))
  apply Or.inr ∘ Or.inr ∘ Or.inr
  constructor
  · obtain ⟨ep,he,σ,i,fire,_,same⟩ := Execution.fired_of_action valid
      (f := row "SS_R" [cls first,cls second,cls fid,cls pi,cls pr,cls secret]) seen
    change ep ∈ [(R[10],R[10].actions[3])] at he
    obtain rfl := List.mem_singleton.mp he
    have fabric : cls (fresh σ "fid") = cls fid := Option.some.inj (col same 2)
    rcases SigmaShares.responder valid fire with generated | ⟨l,leak,_⟩
    · have own : cls (share (fresh σ "rEphsK")) = cls pr := Option.some.inj (col same 4)
      have peer : cls (v σ "iEphpK") = cls pi := Option.some.inj (col same 3)
      have key := shared (PeerCertificates.localR valid fire) generated (own.symm ▸ cr) (peer.symm ▸ ci)
      have field : cls (.app "exp" [v σ "iEphpK",fresh σ "rEphsK"]) = cls secret := Option.some.inj (col same 5)
      unfold Protected at key
      rw [field] at key
      exact Bool.noConfusion (key.symm.trans ((DHNetwork.network valid (x := cls secret) known []).2))
    · exact ⟨l,show ex.trace.actionOccursAt (row "Leak_IPK" [cls fid]) l from fabric ▸ leak⟩
  · apply Classical.byContradiction
    intro no
    exact forward ⟨seen,no,ci,cr⟩ ⟨u,known⟩

#tamarin_check_axioms proof
end MatterCASE.boundary_SS_R
