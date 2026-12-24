import TamarinDyLean.ProtocolProofs.ActionArguments
import External.ikev2_rfc8784_psk.IKEv2_PSK_main.AuthAgreement

namespace IKEv2PSK_main.InitialChild_aliveness_R
open Tamarin.Semantics PresharedKeys AuthPayload AuthAgreement

theorem proof : IKEv2PSK_main.InitialChild_aliveness_R := by
  intro tr adm θ _ si _ sr _ a _ b _ key _ i seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,k,fire,rfl,same⟩ := Execution.fired_of_action valid
    (f := row "IKE_ChildSA_InitialR" [cls si,cls sr,cls a,cls b,cls key]) seen
  change ep ∈ [(R[7],R[7].actions[5])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨τ,j,lt,peer,matchPeer,_⟩ := responderPeer valid fire
  have aEq : cls (pub τ "I") = cls a := matchPeer.init.symm.trans (Option.some.inj (col same 2))
  have built (n : Nat) (hn : n < 2) := T.built_term (by intro h; contradiction) peer.sorted
    (R[6].actions[1].args[n]'hn) (List.all_eq_true.mp (by decide : R[6].actions[1].args.all (·.declared T.sig) = true) _ (List.getElem_mem ..))
  refine ⟨_,built 1 (by decide),((j+1 : Nat) : Rat),?_,?_⟩
  · change ex.trace.actionOccursAt (row "IKE_SA_AlivenessAgentB" [cls a,_]) _
    rw [← aEq]
    exact (peer.firingAt valid).action R[6].actions[1] (List.getElem_mem ..)
  · change ((j+1 : Nat) : Rat) < ((k+1 : Nat) : Rat)
    exact_mod_cast Nat.add_lt_add_right lt 1

#tamarin_check_axioms proof
end IKEv2PSK_main.InitialChild_aliveness_R
