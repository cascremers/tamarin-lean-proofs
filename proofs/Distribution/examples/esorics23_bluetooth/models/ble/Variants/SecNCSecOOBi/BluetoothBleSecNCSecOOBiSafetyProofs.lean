import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCSecOOBi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_SecNCSecOOBi

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "InitiatorFinishedSecPairing",
    "ResponderFinishedSecPairing",
    "InitSecExpectKeysize",
    "RespSecExpectKeysize",
    "InitEndedDHKeyCheck",
    "RespEndedDHKeyCheck",
    "InitSendDHKeyCheck",
    "RespEndedStep2",
    "InitEndedStep2",
    "RespDoneSecOOBexchange",
    "InitUserProceed",
    "RespWaitOOBOutput",
    "InitOOBchannel",
    "RespTriggerUserInteraction" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secNC_secOOBi_auth_init_proof : secNC_secOOBi_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secNC_secOOBi_auth_init.deep rfl (by decide +kernel)

theorem secNC_secOOBi_auth_resp_proof : secNC_secOOBi_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secNC_secOOBi_auth_resp.deep rfl (by decide +kernel)

theorem secNC_secOOBi_weaksecret_init_proof : secNC_secOOBi_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secNC_secOOBi_weaksecret_init.deep rfl (by decide +kernel)

theorem secNC_secOOBi_weaksecret_resp_proof : secNC_secOOBi_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secNC_secOOBi_weaksecret_resp.deep rfl (by decide +kernel)

theorem secNC_secOOBi_double_impersonation_proof : secNC_secOOBi_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secNC_secOOBi_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecNCSecOOBi
