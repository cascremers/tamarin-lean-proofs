import TamarinDyLean.Replay.Kernel
import External.ikev2_rfc8784_psk.IKEv2_PSK_main.PresharedKeys
import TamarinDyLean.ProtocolProofs.IndexedBudget

namespace IKEv2PSK_main.IKE_SA_injective_agreement_R
open Tamarin.Semantics PresharedKeys

theorem proof : IKEv2PSK_main.IKE_SA_injective_agreement_R := by
  intro tr adm θ _ si _ sr _ ni _ nr _ a _ b _ key _ i j k ⟨_,first,_,second⟩
  exact IndexedBudget.uniqueTime (T := T) [("StateInitI",2)] [("IKE_SA_WeakAgreementI",0)]
    (by decide +kernel) (by decide +kernel) adm.1 (cls si) rfl rfl first second

#tamarin_check_axioms proof
end IKEv2PSK_main.IKE_SA_injective_agreement_R
