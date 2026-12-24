import TamarinDyLean.ProtocolProofs.ActionArguments
import External.ikev2_rfc8784_psk.IKEv2_PSK_main.ChildKeys

namespace IKEv2PSK_main.Initial_child_non_injective_agreement_R_partial
open Tamarin.Semantics PresharedKeys AuthPayload AuthAgreement AuthOrigin SessionParameters ChildKeys

theorem proof : IKEv2PSK_main.Initial_child_non_injective_agreement_R_partial := by
  intro tr adm θ _ si _ sr _ a _ b _ key _ i seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,k,fire,rfl,same⟩ := Execution.fired_of_action valid
    (f := row "IKE_ChildSA_InitialR" [cls si,cls sr,cls a,cls b,cls key]) seen
  change ep ∈ [(R[7],R[7].actions[5])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨τ,j,lt,peer,matchPeer,ppk⟩ := responderPeer valid fire
  have aEq : cls (pub τ "I") = cls a := matchPeer.init.symm.trans (Option.some.inj (col same 2))
  have bEq : cls (pub τ "R") = cls b := matchPeer.resp.symm.trans (Option.some.inj (col same 3))
  have pm := matching ((SessionParameters.responder valid fire).symm.trans (parts matchPeer.material).2)
  have keyEq := (responderKey matchPeer pm ppk).symm.trans (Option.some.inj (col same 4))
  have built (n : Nat) (hn : n < 4) := T.built_term (by intro h; contradiction) peer.sorted
    (R[6].actions[3].args[n]'hn) (List.all_eq_true.mp (by decide : R[6].actions[3].args.all (·.declared T.sig) = true) _ (List.getElem_mem ..))
  refine ⟨_,built 0 (by decide),((j+1 : Nat) : Rat),?_,?_⟩
  · change ex.trace.actionOccursAt (row "IKE_SA_InitialChildPriorI" [_,cls a,cls b,cls key]) _
    rw [← aEq,← bEq,← keyEq]
    exact (peer.firingAt valid).action R[6].actions[3] (List.getElem_mem ..)
  · change ((j+1 : Nat) : Rat) < ((k+1 : Nat) : Rat)
    exact_mod_cast Nat.add_lt_add_right lt 1

#tamarin_check_axioms proof
end IKEv2PSK_main.Initial_child_non_injective_agreement_R_partial
