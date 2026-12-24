import TamarinTestsConfig.BluetoothBleSecNCLegJW
import TamarinTestsConfig.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_SecNCLegJW

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "InitiatorFinishedSecPairing",
    "InitSecExpectKeysize",
    "InitEndedDHKeyCheck",
    "InitSendDHKeyCheck",
    "InitEndedStep2",
    "InitUserProceed",
    "RespTriggerUserInteraction" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secNC_legJW_auth_init_proof : secNC_legJW_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secNC_legJW_auth_init.deep rfl (by decide +kernel)

theorem secNC_legJW_weaksecret_init_proof : secNC_legJW_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secNC_legJW_weaksecret_init.deep rfl (by decide +kernel)

theorem secNC_legJW_double_impersonation_proof : secNC_legJW_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secNC_legJW_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecNCLegJW
