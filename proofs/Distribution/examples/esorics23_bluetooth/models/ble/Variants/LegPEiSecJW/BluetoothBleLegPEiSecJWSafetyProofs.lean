import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEiSecJW.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_LegPEiSecJW

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "InitiatorFinishedLegPairing",
    "InitExpectKeysize",
    "InitDonePairing",
    "InitSentRandom",
    "InitSentConfirm",
    "InitDoLegPairing",
    "InitUserProceed",
    "RespTriggerUserInteraction" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem legPEi_secJW_auth_init_proof : legPEi_secJW_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPEi_secJW_auth_init.deep rfl (by decide +kernel)

theorem legPEi_secJW_weaksecret_init_proof : legPEi_secJW_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPEi_secJW_weaksecret_init.deep rfl (by decide +kernel)

theorem legPEi_secJW_double_impersonation_proof : legPEi_secJW_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPEi_secJW_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEiSecJW
