import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBSecOOBo.Theory
import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBSecOOBo.BluetoothBleLegOOBSecOOBoFunctionalProofs
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsChannel

namespace BluetoothLowEnergyPairing_LegOOBSecOOBo
open Bluetooth.Channel Bluetooth.Functionality Tamarin.Semantics

private def missing : List String :=
  [ "ResponderFinishedSecPairing",
    "RespSecExpectKeysize",
    "RespEndedDHKeyCheck" ]

private theorem closedMissing : closedExcept deep missing outOfBand.blocked = true := by
  decide +kernel

theorem legOOB_secOOBo_auth_resp_proof : legOOB_secOOBo_auth_resp :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing legOOB_secOOBo_auth_resp.deep rfl (by decide +kernel)

theorem legOOB_secOOBo_weaksecret_resp_proof : legOOB_secOOBo_weaksecret_resp :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing legOOB_secOOBo_weaksecret_resp.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_LegOOBSecOOBo
