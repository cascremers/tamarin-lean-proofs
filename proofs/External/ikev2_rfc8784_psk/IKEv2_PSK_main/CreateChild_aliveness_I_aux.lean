import TamarinDyLean.ProtocolProofs.ActionArguments
import External.ikev2_rfc8784_psk.IKEv2_PSK_main.FullAgreement

namespace IKEv2PSK_main.CreateChild_aliveness_I_aux
open Tamarin.Semantics PresharedKeys AuthPayload AuthOrigin AuthAgreement FullAgreement

theorem proof : IKEv2PSK_main.CreateChild_aliveness_I_aux := by
  intro tr adm θ _ a _ b _ key _ spi _ i seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,k,fire,rfl,same⟩ := Execution.fired_of_action valid
    (f := row "ChildRequestI" [cls a,cls b,cls key,cls spi]) seen
  change ep ∈ [(R[9],R[9].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,τ,j,lt,made,eq⟩ := fire.origin valid R[9].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[7],R[7].conclusions[1]),(R[8],R[8].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact ((by decide : "responder" ≠ "initiator") (literals (Option.some.inj (col eq 0)))).elim
  obtain ⟨κ,l,prior,peer,agree,pm,keys⟩ := FullAgreement.peer valid made
  have keyEq : cls (v τ "generatedKey") = cls key :=
    (Option.some.inj (col eq 6)).trans (Option.some.inj (col same 2))
  have built (n : Nat) (hn : n < 8) := T.built_term (by intro h; contradiction) made.sorted
    (R[8].actions[2].args[n]'hn) (List.all_eq_true.mp (by decide : R[8].actions[2].args.all (·.declared T.sig) = true) _ (List.getElem_mem ..))
  refine ⟨_,built 0 (by decide),_,built 1 (by decide),_,built 2 (by decide),_,built 3 (by decide),
    _,built 4 (by decide),_,built 5 (by decide),_,built 7 (by decide),((l+1 : Nat) : Rat),((j+1 : Nat) : Rat),?_,?_,?_,?_⟩
  · change ex.trace.actionOccursAt (row "IKE_SA_CompletedFullR" [cls (v τ "SPI_init"),cls (v τ "SPI_resp"),
      cls (v τ "n_init"),cls (v τ "n_resp"),cls (pub τ "I"),cls (pub τ "R"),cls key,cls (retained τ)]) _
    rw [pm.spiI,pm.spiR,pm.nonceI,pm.nonceR,agree.init,agree.resp,← keyEq,agree.material,keys]
    exact (peer.firingAt valid).action R[7].actions[4] (List.getElem_mem ..)
  · change ex.trace.actionOccursAt (row "IKE_SA_CompletedFullI" [_,_,_,_,_,_,cls key,_]) _
    rw [← keyEq]
    exact (made.firingAt valid).action R[8].actions[2] (List.getElem_mem ..)
  · change ((l+1 : Nat) : Rat) < ((j+1 : Nat) : Rat)
    exact_mod_cast Nat.add_lt_add_right prior 1
  · change ((j+1 : Nat) : Rat) < ((k+1 : Nat) : Rat)
    exact_mod_cast Nat.add_lt_add_right lt 1

#tamarin_check_axioms proof
end IKEv2PSK_main.CreateChild_aliveness_I_aux
