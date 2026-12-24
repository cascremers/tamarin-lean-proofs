import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBoLegJW.Theory
import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBoLegJW.BluetoothBleSecOOBoLegJWFunctionalProofs
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsChannel

namespace BluetoothLowEnergyPairing_SecOOBoLegJW
open Bluetooth.Channel Bluetooth.Functionality Tamarin.Semantics

private def missing : List String :=
  [ "InitiatorFinishedSecPairing",
    "InitSecExpectKeysize",
    "InitEndedDHKeyCheck" ]

private theorem closedMissing : closedExcept deep missing outOfBand.blocked = true := by
  decide +kernel

theorem secOOBo_legJW_auth_init_proof : secOOBo_legJW_auth_init :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secOOBo_legJW_auth_init.deep rfl (by decide +kernel)

theorem secOOBo_legJW_weaksecret_init_proof : secOOBo_legJW_weaksecret_init :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secOOBo_legJW_weaksecret_init.deep rfl (by decide +kernel)

theorem secOOBo_legJW_double_impersonation_proof : secOOBo_legJW_double_impersonation :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secOOBo_legJW_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBoLegJW
