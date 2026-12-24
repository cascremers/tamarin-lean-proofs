import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEoLegJW.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_LegPEoLegJW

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

theorem legPEo_legJW_auth_init_proof : legPEo_legJW_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPEo_legJW_auth_init.deep rfl (by decide +kernel)

theorem legPEo_legJW_weaksecret_init_proof : legPEo_legJW_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPEo_legJW_weaksecret_init.deep rfl (by decide +kernel)

theorem legPEo_legJW_double_impersonation_proof : legPEo_legJW_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPEo_legJW_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEoLegJW
