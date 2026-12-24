import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBoSecOOBio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsChannel

namespace BluetoothLowEnergyPairing_SecOOBoSecOOBio
open Bluetooth.Channel Bluetooth.Functionality Tamarin.Semantics

private def outOfBand : Flow.Certificate :=
  oob true false true
    [ "InitDoneSecOOBinout_out",
      "InitWaitOOBInout",
      "InitWaitOOBInput",
      "LowEntropy",
      "LowEntropyf4",
      "RespWaitOOBInput",
      "RespWaitOOBOutput" ]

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

theorem secOOBo_secOOBio_auth_resp_proof : secOOBo_secOOBio_auth_resp :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secOOBo_secOOBio_auth_resp.deep rfl (by decide +kernel)

theorem secOOBo_secOOBio_weaksecret_resp_proof : secOOBo_secOOBio_weaksecret_resp :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secOOBo_secOOBio_weaksecret_resp.deep rfl (by decide +kernel)

theorem secOOBo_secOOBio_double_impersonation_proof : secOOBo_secOOBio_double_impersonation :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secOOBo_secOOBio_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBoSecOOBio
