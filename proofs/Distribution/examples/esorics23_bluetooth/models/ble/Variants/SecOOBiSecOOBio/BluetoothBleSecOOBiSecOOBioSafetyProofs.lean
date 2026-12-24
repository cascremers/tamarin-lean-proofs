import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBiSecOOBio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_SecOOBiSecOOBio

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "ResponderFinishedSecPairing",
    "RespSecExpectKeysize",
    "RespEndedDHKeyCheck",
    "RespEndedStep2",
    "RespDoneSecOOBexchange",
    "RespWaitOOBOutput",
    "RespWaitOOBInput",
    "InitOOBchannel",
    "InitWaitOOBOutput",
    "InitWaitOOBInout" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secOOBi_secOOBio_auth_resp_proof : secOOBi_secOOBio_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_secOOBio_auth_resp.deep rfl (by decide +kernel)

theorem secOOBi_secOOBio_weaksecret_resp_proof : secOOBi_secOOBio_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_secOOBio_weaksecret_resp.deep rfl (by decide +kernel)

theorem secOOBi_secOOBio_double_impersonation_proof : secOOBi_secOOBio_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_secOOBio_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBiSecOOBio
