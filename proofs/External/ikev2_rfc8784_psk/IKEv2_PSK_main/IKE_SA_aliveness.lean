import TamarinDyLean.ProtocolProofs.ActionArguments
import External.ikev2_rfc8784_psk.IKEv2_PSK_main.AuthAgreement

namespace IKEv2PSK_main.IKE_SA_aliveness
open Tamarin.Semantics PresharedKeys AuthPayload AuthAgreement

theorem proof : IKEv2PSK_main.IKE_SA_aliveness := by
  intro tr adm θ _ a _ b _ key _ i seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,k,fire,rfl,same⟩ := Execution.fired_of_action valid
    (f := row "IKE_SA_AlivenessAgentA" [cls a,cls b,cls key]) seen
  change ep ∈ [(R[7],R[7].actions[1]),(R[8],R[8].actions[4])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨τ,j,lt,peer,agreement,_⟩ := responderPeer valid fire
    have eq : cls (pub τ "I") = cls b := agreement.init.symm.trans (Option.some.inj (col same 1))
    have built := T.built_term (by intro h; contradiction) peer.sorted (R[6].actions[1].args[1]) (by decide)
    refine ⟨_,built,((j+1 : Nat) : Rat),?_,?_⟩
    · change ex.trace.actionOccursAt (row "IKE_SA_AlivenessAgentB" [cls b,_]) _
      rw [← eq]
      exact (peer.firingAt valid).action R[6].actions[1] (List.getElem_mem ..)
    · change ((j+1 : Nat) : Rat) < ((k+1 : Nat) : Rat)
      exact_mod_cast Nat.add_lt_add_right lt 1
  · obtain ⟨τ,j,lt,peer,agreement,_⟩ := initiatorPeer valid fire
    have eq : cls (pub τ "R") = cls b := agreement.resp.symm.trans (Option.some.inj (col same 1))
    have built := T.built_term (by intro h; contradiction) peer.sorted (R[7].actions[2].args[1]) (by decide)
    refine ⟨_,built,((j+1 : Nat) : Rat),?_,?_⟩
    · change ex.trace.actionOccursAt (row "IKE_SA_AlivenessAgentB" [cls b,_]) _
      rw [← eq]
      exact (peer.firingAt valid).action R[7].actions[2] (List.getElem_mem ..)
    · change ((j+1 : Nat) : Rat) < ((k+1 : Nat) : Rat)
      exact_mod_cast Nat.add_lt_add_right lt 1

#tamarin_check_axioms proof
end IKEv2PSK_main.IKE_SA_aliveness
