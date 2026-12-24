import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWSecOOBo.Theory
import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWSecOOBo.BluetoothBleSecJWSecOOBoFunctionalProofs
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsChannel

namespace BluetoothLowEnergyPairing_SecJWSecOOBo
open Bluetooth.Channel Bluetooth.Functionality Tamarin.Semantics

private def missing : List String :=
  [ "ResponderFinishedSecPairing",
    "RespSecExpectKeysize",
    "RespEndedDHKeyCheck" ]

private theorem closedMissing : closedExcept deep missing outOfBand.blocked = true := by
  decide +kernel

theorem secJW_secOOBo_auth_resp_proof : secJW_secOOBo_auth_resp :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secJW_secOOBo_auth_resp.deep rfl (by decide +kernel)

theorem secJW_secOOBo_weaksecret_resp_proof : secJW_secOOBo_weaksecret_resp :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secJW_secOOBo_weaksecret_resp.deep rfl (by decide +kernel)

theorem secJW_secOOBo_double_impersonation_proof : secJW_secOOBo_double_impersonation :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secJW_secOOBo_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecJWSecOOBo
