import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEiSecOOBi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_SecPEiSecOOBi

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
    "InitSecPESendRandom2",
    "RespWaitOOBOutput",
    "InitOOBchannel",
    "InitSecPESendConfirm2",
    "InitSecPEEndPart1",
    "InitSecPESendRandom1",
    "InitSecPESendConfirm1",
    "InitUserProceed",
    "RespTriggerUserInteraction" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secPEi_secOOBi_auth_init_proof : secPEi_secOOBi_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secPEi_secOOBi_auth_init.deep rfl (by decide +kernel)

theorem secPEi_secOOBi_auth_resp_proof : secPEi_secOOBi_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secPEi_secOOBi_auth_resp.deep rfl (by decide +kernel)

theorem secPEi_secOOBi_weaksecret_init_proof : secPEi_secOOBi_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secPEi_secOOBi_weaksecret_init.deep rfl (by decide +kernel)

theorem secPEi_secOOBi_weaksecret_resp_proof : secPEi_secOOBi_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secPEi_secOOBi_weaksecret_resp.deep rfl (by decide +kernel)

theorem secPEi_secOOBi_double_impersonation_proof : secPEi_secOOBi_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secPEi_secOOBi_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecPEiSecOOBi
