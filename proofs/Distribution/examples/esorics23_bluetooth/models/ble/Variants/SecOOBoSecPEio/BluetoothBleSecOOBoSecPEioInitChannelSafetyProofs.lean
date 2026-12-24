import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBoSecPEio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsChannel

namespace BluetoothLowEnergyPairing_SecOOBoSecPEio
open Bluetooth.Channel Bluetooth.Functionality Tamarin.Semantics

private def outOfBand : Flow.Certificate :=
  oob true true false
    [ "InitDoneSecOOBinout_out",
      "InitWaitOOBInout",
      "InitWaitOOBInput",
      "LowEntropy",
      "LowEntropyf4",
      "RespChooseKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespOOBchannel",
      "RespSecExpectKeysize",
      "RespSecPEEndPart1",
      "RespSecPESendConfirm1",
      "RespSecPESendConfirm2",
      "RespSelectKeysize",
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
    "InitSecExpectKeysize",
    "InitEndedDHKeyCheck" ]

private theorem closedMissing : closedExcept deep missing outOfBand.blocked = true := by
  decide +kernel

theorem secOOBo_secPEio_auth_init_proof : secOOBo_secPEio_auth_init :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secOOBo_secPEio_auth_init.deep rfl (by decide +kernel)

theorem secOOBo_secPEio_weaksecret_init_proof : secOOBo_secPEio_weaksecret_init :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secOOBo_secPEio_weaksecret_init.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBoSecPEio
