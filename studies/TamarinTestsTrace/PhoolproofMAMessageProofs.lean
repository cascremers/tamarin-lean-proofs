import TamarinCorpus.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Phoolproof_MA
import TamarinTestsTrace.PhoolproofSentMessage
import Tamarin.Proofs.Restrictions

namespace Phoolproof_MA

theorem message_authentication_proof : message_authentication :=
  PhoolMessage.human_message.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end Phoolproof_MA
