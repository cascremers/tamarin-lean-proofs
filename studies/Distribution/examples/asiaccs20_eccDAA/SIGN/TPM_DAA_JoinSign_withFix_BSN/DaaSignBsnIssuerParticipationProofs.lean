import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.Theory
import Shared.Commands.DaaIssuerPresenceCommands
import TamarinDyLean.ProtocolProofs.RuleOccurrence
import TamarinDyLean.Equations.ConfluenceCheck
import TamarinDyLean.ProtocolProofs.EquationModel
import TamarinDyLean.ProtocolProofs.LinearStages
import TamarinDyLean.ProtocolProofs.QuotientApplication
import TamarinDyLean.ProtocolProofs.RegisteredBudget

namespace TPM_DAA_JoinSign_withFix_BSN.JoinAlgebra
open Tamarin.Semantics
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

run_cmd DaaIssuerPresenceCommands.algebra ["fst", "snd", "adec", "sdec", "calcE", "calcRB", "calcRD", "calcL_J", "calcE_S", "verifyCre1", "verifyCre2", "verifyCre3", "verifyCre4"]

end TPM_DAA_JoinSign_withFix_BSN.JoinAlgebra

namespace TPM_DAA_JoinSign_withFix_BSN.IssuerPresence
open Tamarin.Semantics JoinAlgebra
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

run_cmd DaaIssuerPresenceCommands.join 9
run_cmd DaaIssuerPresenceCommands.finish 43 94 [4, 8, 7, 5, 6, 9, 10, 11, 12]
run_cmd DaaIssuerPresenceCommands.conclude

end TPM_DAA_JoinSign_withFix_BSN.IssuerPresence

namespace TPM_DAA_JoinSign_withFix_BSN

theorem oracle_auth_aliveness_host_proof : oracle_auth_aliveness_host :=
  IssuerPresence.participation

end TPM_DAA_JoinSign_withFix_BSN
