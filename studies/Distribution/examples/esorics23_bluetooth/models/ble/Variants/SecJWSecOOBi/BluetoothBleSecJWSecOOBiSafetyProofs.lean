import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWSecOOBi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_SecJWSecOOBi

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "ResponderFinishedSecPairing",
    "RespSecExpectKeysize",
    "RespEndedDHKeyCheck",
    "RespEndedStep2",
    "RespDoneSecOOBexchange",
    "RespWaitOOBOutput",
    "InitOOBchannel" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secJW_secOOBi_auth_resp_proof : secJW_secOOBi_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secJW_secOOBi_auth_resp.deep rfl (by decide +kernel)

theorem secJW_secOOBi_weaksecret_resp_proof : secJW_secOOBi_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secJW_secOOBi_weaksecret_resp.deep rfl (by decide +kernel)

theorem secJW_secOOBi_double_impersonation_proof : secJW_secOOBi_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secJW_secOOBi_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecJWSecOOBi
