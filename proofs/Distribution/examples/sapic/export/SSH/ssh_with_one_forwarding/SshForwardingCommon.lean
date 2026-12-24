import Distribution.Shared.SharedProofCommands

namespace SSH.ForwardingProofs
open Lean Elab Command

/-- The two SAPIC exports have different definitions of SSH.deep. Elaborate the
common equational and trace arguments against the imported model. The printed
bounded signature calls its user signature constructor sign_u. -/
private def reuse (body : String) : CommandElabM Unit :=
  SharedProofCommands.check "SSH forwarding common proof" ((body.replace "SSH.Bounded" "SSH.Forwarding").replace "sign_u" "sign")

elab "#forwarding_algebra" : command => reuse (include_str "../Shared/SshBoundedAlgebra.lean")
elab "#forwarding_verification" : command => reuse (include_str "../Shared/SshBoundedVerification.lean")
elab "#forwarding_DH" : command => reuse (include_str "../Shared/SshBoundedChannelKeys.lean")

/-- The user key is allocated by rule 9 in the one-forward model and by rule
8 in the bounded model. Each producer and freshness check is re-evaluated. -/
elab "#forwarding_signing_keys" : command =>
  reuse ((include_str "../Shared/SshBoundedKeys.lean").replace "n = 8 ∧ v = pVar" "n = 9 ∧ v = pVar")

elab "#forwarding_packet_algebra" : command => do
  let [common,_] := (include_str "../Shared/SshBoundedPackets.lean").splitOn "\ndef cipherArgs" | throwError "expected cipherArgs declaration"
  reuse (common ++ "\nend\nend SSH.Bounded.Channel")

elab "#forwarding_state_paths" : command => do
  let [common,_] := (include_str "../Shared/SshBoundedChannelHistory.lean").splitOn "\nabbrev EphemeralSlot" | throwError "expected EphemeralSlot declaration"
  reuse (common ++ "\nend\nend SSH.Bounded.Channel")

end SSH.ForwardingProofs
