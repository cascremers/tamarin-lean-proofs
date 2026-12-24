import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.ReplayModel
import Shared.Commands.DaaIssuerPresenceCommands
import TamarinDyLean.ProtocolProofs.RuleOccurrence
import TamarinDyLean.Equations.ConfluenceCheck
import TamarinDyLean.ProtocolProofs.EquationModel
import TamarinDyLean.ProtocolProofs.LinearStages
import TamarinDyLean.ProtocolProofs.QuotientApplication
import TamarinDyLean.ProtocolProofs.RegisteredBudget

namespace TPM_DAA_JoinQuote_with_fix_BSN.JoinAlgebra
open Tamarin.Semantics
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

run_cmd DaaIssuerPresenceCommands.algebra ["fst", "snd", "adec", "sdec", "calcE", "calcRB", "calcRD", "calcL_J_quot", "calcE_S_quot", "verifyCre1", "verifyCre2", "verifyCre3", "verifyCre4"]

end TPM_DAA_JoinQuote_with_fix_BSN.JoinAlgebra

namespace TPM_DAA_JoinQuote_with_fix_BSN.IssuerPresence
open Tamarin.Semantics JoinAlgebra
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

run_cmd DaaIssuerPresenceCommands.join 9
run_cmd DaaIssuerPresenceCommands.finish 41 98 [4, 8, 7, 5, 6, 9, 10, 11, 12]
run_cmd DaaIssuerPresenceCommands.conclude

end TPM_DAA_JoinQuote_with_fix_BSN.IssuerPresence

namespace TPM_DAA_JoinQuote_with_fix_BSN

theorem oracle_auth_aliveness_host_proof : oracle_auth_aliveness_host :=
  IssuerPresence.participation

end TPM_DAA_JoinQuote_with_fix_BSN
