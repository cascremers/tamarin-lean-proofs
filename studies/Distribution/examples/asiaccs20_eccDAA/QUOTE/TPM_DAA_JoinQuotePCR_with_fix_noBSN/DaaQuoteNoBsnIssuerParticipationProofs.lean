import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.ReplayModel
import Shared.Commands.DaaIssuerPresenceCommands
import TamarinDyLean.ProtocolProofs.RuleOccurrence
import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.DaaQuoteNoBsnVerification

namespace TPM_DAA_JoinQuote_with_fix_noBSN.IssuerPresence
open Tamarin.Semantics Unforgeable
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

run_cmd DaaIssuerPresenceCommands.join 8
run_cmd DaaIssuerPresenceCommands.finish 39 96 [4, 7, 5, 6, 8, 9, 10, 11]
run_cmd DaaIssuerPresenceCommands.conclude

end TPM_DAA_JoinQuote_with_fix_noBSN.IssuerPresence

namespace TPM_DAA_JoinQuote_with_fix_noBSN

theorem oracle_auth_aliveness_host_proof : oracle_auth_aliveness_host :=
  IssuerPresence.participation

end TPM_DAA_JoinQuote_with_fix_noBSN
