import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEioSecOOBo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsChannel

namespace BluetoothClassicPairing_SecPEioSecOOBo
open Bluetooth.Channel Bluetooth.Functionality Tamarin.Semantics

private def outOfBand : Flow.Certificate :=
  oob false false false
    [ "InitEndedDHKeyCheck",
      "InitEndedStep2",
      "InitOOBchannel",
      "InitSecPEEndPart1",
      "InitSecPESendConfirm1",
      "InitSecPESendConfirm2",
      "InitSecPESendRandom1",
      "InitSecPESendRandom2",
      "InitSendDHKeyCheck",
      "InitUserProceed",
      "LowEntropy",
      "LowEntropyf1",
      "OracleLK",
      "RespDoneSecOOBinout_out",
      "RespTriggerUserInteraction",
      "RespWaitOOBInout",
      "RespWaitOOBInput",
      "RespWaitUserConfirm",
      "RespWaitUserInout",
      "RespWaitUserInput" ]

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
  [ "ResponderFinishedSecPairing",
    "RespEndedDHKeyCheck" ]

private theorem closedMissing : closedExcept deep missing outOfBand.blocked = true := by
  decide +kernel

theorem secPEio_secOOBo_auth_resp_proof : secPEio_secOOBo_auth_resp :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secPEio_secOOBo_auth_resp.deep rfl (by decide +kernel)

theorem secPEio_secOOBo_weaksecret_resp_proof : secPEio_secOOBo_weaksecret_resp :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secPEio_secOOBo_weaksecret_resp.deep rfl (by decide +kernel)

end BluetoothClassicPairing_SecPEioSecOOBo
