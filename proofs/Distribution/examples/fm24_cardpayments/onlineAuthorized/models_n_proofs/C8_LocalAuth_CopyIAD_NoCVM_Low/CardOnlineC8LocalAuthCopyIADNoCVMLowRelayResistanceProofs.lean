import Distribution.examples.fm24_cardpayments.onlineAuthorized.models_n_proofs.C8_LocalAuth_CopyIAD_NoCVM_Low.ReplayModel
import Distribution.examples.fm24_cardpayments.Shared.Relay.CardRelayPhases

namespace C8_LocalAuth_CopyIAD_NoCVM_Low
open Tamarin.Semantics

theorem relay_resistance_proof : relay_resistance := by
  intro tr adm θ ht pan _ challenge _ response _ u check
  obtain ⟨ex,ok,rfl⟩ := adm.1
  exact CardAuthentication.relayPhases ok adm θ ht (by decide +kernel) check

end C8_LocalAuth_CopyIAD_NoCVM_Low
