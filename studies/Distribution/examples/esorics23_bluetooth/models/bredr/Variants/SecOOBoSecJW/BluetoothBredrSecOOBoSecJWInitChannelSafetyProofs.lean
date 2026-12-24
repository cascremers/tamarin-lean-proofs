import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBoSecJW.Theory
import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBoSecJW.BluetoothBredrSecOOBoSecJWFunctionalProofs
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsChannel

namespace BluetoothClassicPairing_SecOOBoSecJW
open Bluetooth.Channel Bluetooth.Functionality Tamarin.Semantics

private def missing : List String :=
  [ "InitiatorFinishedSecPairing",
    "InitEndedDHKeyCheck" ]

private theorem closedMissing : closedExcept deep missing outOfBand.blocked = true := by
  decide +kernel

theorem secOOBo_secJW_auth_init_proof : secOOBo_secJW_auth_init :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secOOBo_secJW_auth_init.deep rfl (by decide +kernel)

theorem secOOBo_secJW_weaksecret_init_proof : secOOBo_secJW_weaksecret_init :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secOOBo_secJW_weaksecret_init.deep rfl (by decide +kernel)

theorem secOOBo_secJW_double_impersonation_proof : secOOBo_secJW_double_impersonation :=
  Bluetooth.Safety.of_blocked deep missing outOfBand.blocked noChannelConfirmation
    closedMissing secOOBo_secJW_double_impersonation.deep rfl (by decide +kernel)

end BluetoothClassicPairing_SecOOBoSecJW
