import TamarinDyLean.ProtocolProofs.ActionArguments
import External.ikev2_rfc8784_psk.IKEv2_PSK_main.AuthAgreement

namespace IKEv2PSK_main.IKE_SA_weak_agreement_R
open Tamarin.Semantics PresharedKeys AuthPayload AuthAgreement

theorem proof : IKEv2PSK_main.IKE_SA_weak_agreement_R := by
  intro tr adm θ _ si _ sr _ ni _ nr _ a _ b _ key _ i seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,k,fire,rfl,same⟩ := Execution.fired_of_action valid
    (f := row "IKE_SA_CompletedTightR" [cls si,cls sr,cls ni,cls nr,cls a,cls b,cls key]) seen
  change ep ∈ [(R[7],R[7].actions[3])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨τ,j,lt,peer,matchPeer,_⟩ := responderPeer valid fire
  have aEq : cls (pub τ "I") = cls a := matchPeer.init.symm.trans (Option.some.inj (col same 4))
  have bEq : cls (pub τ "R") = cls b := matchPeer.resp.symm.trans (Option.some.inj (col same 5))
  have built (n : Nat) (hn : n < 7) := T.built_term (by intro h; contradiction) peer.sorted
    (R[6].actions[2].args[n]'hn) (List.all_eq_true.mp (by decide : R[6].actions[2].args.all (·.declared T.sig) = true) _ (List.getElem_mem ..))
  refine ⟨_,built 0 (by decide),_,built 1 (by decide),_,built 2 (by decide),_,built 3 (by decide),_,built 6 (by decide),((j+1 : Nat) : Rat),?_,?_⟩
  · change ex.trace.actionOccursAt (row "IKE_SA_WeakAgreementI" [_,_,_,_,cls a,cls b,_]) _
    rw [← aEq,← bEq]
    exact (peer.firingAt valid).action R[6].actions[2] (List.getElem_mem ..)
  · change ((j+1 : Nat) : Rat) < ((k+1 : Nat) : Rat)
    exact_mod_cast Nat.add_lt_add_right lt 1

#tamarin_check_axioms proof
end IKEv2PSK_main.IKE_SA_weak_agreement_R
