import TamarinDyLean.Replay.Kernel
import CorpusLarge.Ikev2Rfc8784Psk.PresharedKeys
import TamarinDyLean.ProtocolProofs.IndexedBudget

namespace IKEv2PSK_main.IKE_SA_injective_agreement_I
open Tamarin.Semantics PresharedKeys

theorem proof : IKEv2PSK_main.IKE_SA_injective_agreement_I := by
  intro tr adm θ _ si _ sr _ ni _ nr _ a _ b _ key _ i j k ⟨_,first,_,second⟩
  exact IndexedBudget.uniqueTime (T := T) [("StateInitR",3)] [("IKE_SA_CompletedTightR",1)]
    (by decide +kernel) (by decide +kernel) adm.1 (cls sr) rfl rfl first second

#tamarin_check_axioms proof
end IKEv2PSK_main.IKE_SA_injective_agreement_I
