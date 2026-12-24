import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBoSecPEo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsChannel

namespace BluetoothClassicPairing_SecOOBoSecPEo
open Bluetooth.Channel Bluetooth.Functionality Tamarin.Semantics

private def outOfBand : Flow.Certificate :=
  oob false true false
    [ "InitDoneSecOOBinout_out",
      "InitWaitOOBInout",
      "InitWaitOOBInput",
      "LowEntropy",
      "LowEntropyf1",
      "OracleLK",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespOOBchannel",
      "RespSecPEEndPart1",
      "RespSecPESendConfirm1",
      "RespSecPESendConfirm2",
      "RespUserProceed" ]

set_option maxHeartbeats 2500000 in
private theorem noChannelConfirmation {ex : Execution FV PV deep.sig.equations}
    (valid : ex.Valid deep.sig deep.protocolAndDeductionRules)
    {i r σ} (fire : Execution.Fired deep ex i r σ)
    (member : r ∈ deep.protocolAndDeductionRules ++ [freshRule]) (name : r.name ∈ outOfBand.blocked) :
    False :=
  impossible deep outOfBand (by bluetooth_channel_equations)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    valid fire member name

private def missing : List String :=
  [ "InitiatorFinishedSecPairing",
    "InitEndedDHKeyCheck" ]

private theorem closedMissing : closedExcept deep missing outOfBand.blocked = true := by
  decide +kernel

theorem secOOBo_secPEo_auth_init_proof : secOOBo_secPEo_auth_init :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secOOBo_secPEo_auth_init.deep rfl (by decide +kernel)

theorem secOOBo_secPEo_weaksecret_init_proof : secOOBo_secPEo_weaksecret_init :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secOOBo_secPEo_weaksecret_init.deep rfl (by decide +kernel)

end BluetoothClassicPairing_SecOOBoSecPEo
