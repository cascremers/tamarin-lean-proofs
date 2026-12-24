import External.ikev2_rfc8784_psk.IKEv2_PSK_main.CompletionAgreement
import External.ikev2_rfc8784_psk.IKEv2_PSK_main.UniqueSession

namespace IKEv2PSK_main.IKE_SA_injective_agreement_R_v2
open Tamarin.Semantics PresharedKeys AuthPayload AuthOrigin AuthAgreement

private theorem origin {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {xs : List Q} {i}
    (seen : ex.trace.actionOccursAt (row "IKE_SA_WeakAgreementI" xs) i) :
    ∃ σ j, Execution.Fired T ex j R[6] σ ∧ i = ((j+1 : Nat) : Rat) ∧ some (cls (materialI σ)) = xs[6]? := by
  obtain ⟨ep,he,σ,k,fire,rfl,same⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[6],R[6].actions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨σ,k,fire,rfl,col same 6⟩

theorem proof : IKEv2PSK_main.IKE_SA_injective_agreement_R_v2 := by
  intro tr adm θ _ si _ sr _ ni _ nr _ a _ b _ key _ i seen
  obtain ⟨j,partner,lt⟩ := CompletionAgreement.atResponder
    (xs := [cls si,cls sr,cls ni,cls nr,cls a,cls b,cls key]) adm.1 seen
  refine ⟨j,partner,lt,?_⟩
  rintro ⟨s',_,t',_,n',_,m',_,a',_,b',_,i',other,diff⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨σ,k,fire,rfl,eq⟩ := origin valid partner
  obtain ⟨τ,l,fire',rfl,eq'⟩ := origin valid (xs := [cls s',cls t',cls n',cls m',cls a',cls b',cls key]) other
  have sm : cls (materialI τ) = cls (materialI σ) := Option.some.inj (eq'.trans eq.symm)
  obtain rfl := UniqueSession.init valid fire' fire (parts (parts sm).2).1
  exact diff rfl

#tamarin_check_axioms proof
end IKEv2PSK_main.IKE_SA_injective_agreement_R_v2
