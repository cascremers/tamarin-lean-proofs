import Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import Distribution.Shared.SharedProofCommands
import Shared.Inputs.AndrewRpcProofInputs

open DY Tamarin
open Tamarin.Notation

namespace ModifiedAndrewSecureRPC

run_cmd do
  let [_, tail] := AndrewRpcProofInputs.proof.splitOn "namespace AndrewSecureRPC\n"
    | throwError "expected the Andrew RPC proof namespace"
  let [common, _] := tail.splitOn "/- The fourth message"
    | throwError "expected the fourth-message definition"
  SharedProofCommands.check "AndrewRpcSecrecyProofs.lean" common

/-- The modified protocol includes the initiator's challenge after the new nonce. -/
private def finalTail (nonce challenge : Bytes) : Bytes := ⟪nonce, challenge⟫

private theorem finalTail_pub {nonce challenge : Bytes} {tr : ProofTrace}
    (hn : nonce.Publishable tr) (hc : challenge.Publishable tr) : (finalTail nonce challenge).Publishable tr :=
  pair_pub hn hc

run_cmd do
  let [_, tail] := AndrewRpcProofInputs.proof.splitOn "theorem b2_ok :"
    | throwError "expected the fourth-message rules"
  let [body, _] := tail.splitOn "end AndrewSecureRPC"
    | throwError "expected the end of the Andrew RPC proof"
  SharedProofCommands.check "AndrewRpcSecrecyProofs.lean" ("theorem b2_ok :" ++
    body.replace "theorem secrecy_proof :" "theorem key_confidentiality :")

theorem secrecy_proof : secrecy := key_confidentiality

end ModifiedAndrewSecureRPC
