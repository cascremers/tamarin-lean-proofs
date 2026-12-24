import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEiLegJW.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_SecPEiLegJW

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "InitiatorFinishedSecPairing",
    "InitSecExpectKeysize",
    "InitEndedDHKeyCheck",
    "InitSendDHKeyCheck",
    "InitEndedStep2",
    "InitSecPESendRandom2",
    "InitSecPESendConfirm2",
    "InitSecPEEndPart1",
    "InitSecPESendRandom1",
    "InitSecPESendConfirm1",
    "InitUserProceed",
    "RespTriggerUserInteraction" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secPEi_legJW_auth_init_proof : secPEi_legJW_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secPEi_legJW_auth_init.deep rfl (by decide +kernel)

theorem secPEi_legJW_weaksecret_init_proof : secPEi_legJW_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secPEi_legJW_weaksecret_init.deep rfl (by decide +kernel)

theorem secPEi_legJW_double_impersonation_proof : secPEi_legJW_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secPEi_legJW_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecPEiLegJW
