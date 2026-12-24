import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBoSecOOBo.Theory
import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBoSecOOBo.BluetoothBleSecOOBoSecOOBoFunctionalProofs
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsChannel

namespace BluetoothLowEnergyPairing_SecOOBoSecOOBo
open Bluetooth.Channel Bluetooth.Functionality Tamarin.Semantics

private def missing : List String :=
  [ "InitiatorFinishedSecPairing",
    "InitSecExpectKeysize",
    "InitEndedDHKeyCheck" ]

private theorem closedMissing : closedExcept deep missing outOfBand.blocked = true := by
  decide +kernel

theorem secOOBo_secOOBo_auth_init_proof : secOOBo_secOOBo_auth_init :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secOOBo_secOOBo_auth_init.deep rfl (by decide +kernel)

theorem secOOBo_secOOBo_weaksecret_init_proof : secOOBo_secOOBo_weaksecret_init :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secOOBo_secOOBo_weaksecret_init.deep rfl (by decide +kernel)

theorem secOOBo_secOOBo_double_impersonation_proof : secOOBo_secOOBo_double_impersonation :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secOOBo_secOOBo_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBoSecOOBo
