import External.ikev2_rfc8784_psk.IKEv2_PSK_main.Initial_child_non_injective_agreement_I_partial
import External.ikev2_rfc8784_psk.IKEv2_PSK_main.UniqueSession

namespace IKEv2PSK_main.Initial_child_injective_agreement_I_partial
open Tamarin.Semantics PresharedKeys AuthPayload AuthOrigin AuthAgreement ChildKeys

private theorem origin {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {xs : List Q} {i}
    (seen : ex.trace.actionOccursAt (row "IKE_ChildSA_InitialR" xs) i) :
    ∃ σ j, Execution.Fired T ex j R[7] σ ∧ i = ((j+1 : Nat) : Rat) ∧
      some (cls (keys (authKey (v σ "ppk") (materialR σ) "d") σ)) = xs[4]? := by
  obtain ⟨ep,he,σ,k,fire,rfl,same⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[7],R[7].actions[5])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨σ,k,fire,rfl,col same 4⟩

theorem proof : IKEv2PSK_main.Initial_child_injective_agreement_I_partial := by
  intro tr adm θ ht si hs sr hr a ha b hb key hk i seen
  obtain ⟨s',hs',t',ht',j,partner,lt⟩ := Initial_child_non_injective_agreement_I_partial.proof tr adm θ ht si hs sr hr a ha b hb key hk i seen
  refine ⟨s',hs',t',ht',j,partner,lt,?_⟩
  rintro ⟨a',_,b',_,s'',_,t'',_,i',other,diff⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨σ,k,fire,rfl,eq⟩ := origin valid (xs := [cls s',cls t',cls a,cls b,cls key]) partner
  obtain ⟨τ,l,fire',rfl,eq'⟩ := origin valid (xs := [cls s'',cls t'',cls a',cls b',cls key]) other
  have sm := nonces (Option.some.inj (eq'.trans eq.symm))
  obtain rfl := UniqueSession.resp valid fire' fire sm.2
  exact diff rfl

#tamarin_check_axioms proof
end IKEv2PSK_main.Initial_child_injective_agreement_I_partial
