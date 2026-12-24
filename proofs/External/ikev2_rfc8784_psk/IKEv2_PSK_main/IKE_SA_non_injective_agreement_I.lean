import External.ikev2_rfc8784_psk.IKEv2_PSK_main.CompletionAgreement

namespace IKEv2PSK_main.IKE_SA_non_injective_agreement_I
open PresharedKeys

theorem proof : IKEv2PSK_main.IKE_SA_non_injective_agreement_I := by
  intro tr adm θ _ si _ sr _ ni _ nr _ a _ b _ key _ i seen
  exact CompletionAgreement.atInitiator (xs := [cls si,cls sr,cls ni,cls nr,cls a,cls b,cls key]) adm.1 seen

#tamarin_check_axioms proof
end IKEv2PSK_main.IKE_SA_non_injective_agreement_I
