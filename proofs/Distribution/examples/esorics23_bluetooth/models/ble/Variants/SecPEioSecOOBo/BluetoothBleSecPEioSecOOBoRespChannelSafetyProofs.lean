import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEioSecOOBo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsChannel

namespace BluetoothLowEnergyPairing_SecPEioSecOOBo
open Bluetooth.Channel Bluetooth.Functionality Tamarin.Semantics

private def outOfBand : Flow.Certificate :=
  oob true false false
    [ "InitChooseKeysize",
      "InitEndedDHKeyCheck",
      "InitEndedStep2",
      "InitOOBchannel",
      "InitSecExpectKeysize",
      "InitSecPEEndPart1",
      "InitSecPESendConfirm1",
      "InitSecPESendConfirm2",
      "InitSecPESendRandom1",
      "InitSecPESendRandom2",
      "InitSelectKeysize",
      "InitSendDHKeyCheck",
      "InitUserProceed",
      "LowEntropy",
      "LowEntropyf4",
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
    "RespSecExpectKeysize",
    "RespEndedDHKeyCheck" ]

private theorem closedMissing : closedExcept deep missing outOfBand.blocked = true := by
  decide +kernel

theorem secPEio_secOOBo_auth_resp_proof : secPEio_secOOBo_auth_resp :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secPEio_secOOBo_auth_resp.deep rfl (by decide +kernel)

theorem secPEio_secOOBo_weaksecret_resp_proof : secPEio_secOOBo_weaksecret_resp :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secPEio_secOOBo_weaksecret_resp.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecPEioSecOOBo
