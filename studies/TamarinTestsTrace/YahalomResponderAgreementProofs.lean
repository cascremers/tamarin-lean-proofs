import TamarinTests.BeyondYahalom
import TamarinTestsTrace.YahalomResponderKeyOrigins
import TamarinTestsTrace.YahalomResponderNonce

namespace Yahalom

/-- The initiator responded to this fresh responder challenge using the
same session key and the same initiator nonce. -/
theorem noninjectiveagreement_B_proof : noninjectiveagreement_B := by
  intro tr hr lin res A B t i hi
  obtain ⟨k,na,nb,rfl,earlier | compromised⟩ := ResponderAgreement.prior_candidate hr hi
  · exact ResponderNonce.finish hr lin res hi earlier
  · exact .inr compromised

end Yahalom
