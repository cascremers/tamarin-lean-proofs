import External.ikev2_rfc8784_psk.IKEv2_PSK_main.CompletionAgreement
import TamarinDyLean.ProtocolProofs.IndexedBudget

namespace IKEv2PSK_main.IKE_SA_injective_agreement_I_v2
open Tamarin.Semantics PresharedKeys

theorem proof : IKEv2PSK_main.IKE_SA_injective_agreement_I_v2 := by
  intro tr adm θ _ si _ sr _ ni _ nr _ a _ b _ key _ i seen
  obtain ⟨j,partner,lt⟩ := CompletionAgreement.atInitiator
    (xs := [cls si,cls sr,cls ni,cls nr,cls a,cls b,cls key]) adm.1 seen
  refine ⟨j,partner,lt,?_⟩
  rintro ⟨a',_,b',_,i',other,diff⟩
  apply diff
  exact IndexedBudget.uniqueTime (T := T) [("StateInitI",2),("TempSecurityAssociation",4)]
    [("IKE_SA_CompletedTightI",0)] (by decide +kernel) (by decide +kernel) adm.1 (cls si) rfl rfl other seen

#tamarin_check_axioms proof
end IKEv2PSK_main.IKE_SA_injective_agreement_I_v2
