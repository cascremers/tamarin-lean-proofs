import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBiSecOOBi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_SecOOBiSecOOBi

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
    "InitSecOOBSendRandom",
    "RespWaitOOBOutput",
    "InitOOBchannel",
    "InitDoneSecOOBexchange",
    "InitWaitOOBOutput",
    "InitWaitOOBInout",
    "RespOOBchannel",
    "RespWaitOOBInout" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secOOBi_secOOBi_auth_init_proof : secOOBi_secOOBi_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_secOOBi_auth_init.deep rfl (by decide +kernel)

theorem secOOBi_secOOBi_auth_resp_proof : secOOBi_secOOBi_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_secOOBi_auth_resp.deep rfl (by decide +kernel)

theorem secOOBi_secOOBi_weaksecret_init_proof : secOOBi_secOOBi_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_secOOBi_weaksecret_init.deep rfl (by decide +kernel)

theorem secOOBi_secOOBi_weaksecret_resp_proof : secOOBi_secOOBi_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_secOOBi_weaksecret_resp.deep rfl (by decide +kernel)

theorem secOOBi_secOOBi_double_impersonation_proof : secOOBi_secOOBi_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_secOOBi_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBiSecOOBi
