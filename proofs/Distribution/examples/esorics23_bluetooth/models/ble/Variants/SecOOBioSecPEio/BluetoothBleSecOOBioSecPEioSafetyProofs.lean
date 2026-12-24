import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBioSecPEio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_SecOOBioSecPEio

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
    "RespSecPESendConfirm2",
    "InitSecOOBSendRandom",
    "RespSecPEEndPart1",
    "InitDoneSecOOBexchange",
    "RespSecPESendConfirm1",
    "InitWaitOOBOutput",
    "InitWaitOOBInput",
    "RespOOBchannel",
    "RespUserProceed" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secOOBio_secPEio_auth_init_proof : secOOBio_secPEio_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_secPEio_auth_init.deep rfl (by decide +kernel)

theorem secOOBio_secPEio_auth_resp_proof : secOOBio_secPEio_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_secPEio_auth_resp.deep rfl (by decide +kernel)

theorem secOOBio_secPEio_weaksecret_init_proof : secOOBio_secPEio_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_secPEio_weaksecret_init.deep rfl (by decide +kernel)

theorem secOOBio_secPEio_weaksecret_resp_proof : secOOBio_secPEio_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_secPEio_weaksecret_resp.deep rfl (by decide +kernel)

theorem secOOBio_secPEio_double_impersonation_proof : secOOBio_secPEio_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_secPEio_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBioSecPEio
