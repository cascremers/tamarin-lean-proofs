import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.Theory
import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.YahalomLoweResponderKeyOrigins
import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.YahalomLoweResponderNonce

namespace YahalomLowe

/-- The initiator responded to this fresh responder challenge using the
same session key and the same initiator nonce. -/
theorem noninjectiveagreement_B_proof : noninjectiveagreement_B := by
  intro tr hr lin res A B t i hi
  obtain ⟨k,na,nb,rfl,earlier | compromised⟩ := ResponderAgreement.prior_candidate hr hi
  · exact ResponderNonce.finish hr lin res hi earlier
  · exact .inr compromised

end YahalomLowe
