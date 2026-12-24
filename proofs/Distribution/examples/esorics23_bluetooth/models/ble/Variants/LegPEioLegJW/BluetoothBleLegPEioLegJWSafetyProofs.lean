import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEioLegJW.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_LegPEioLegJW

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

theorem legPEio_legJW_auth_init_proof : legPEio_legJW_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPEio_legJW_auth_init.deep rfl (by decide +kernel)

theorem legPEio_legJW_weaksecret_init_proof : legPEio_legJW_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPEio_legJW_weaksecret_init.deep rfl (by decide +kernel)

theorem legPEio_legJW_double_impersonation_proof : legPEio_legJW_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPEio_legJW_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEioLegJW
