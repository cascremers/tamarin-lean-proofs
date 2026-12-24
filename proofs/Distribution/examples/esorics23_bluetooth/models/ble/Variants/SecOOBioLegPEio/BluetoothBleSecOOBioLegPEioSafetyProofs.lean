import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBioLegPEio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_SecOOBioLegPEio

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "InitiatorFinishedSecPairing",
    "ResponderFinishedLegPairing",
    "InitSecExpectKeysize",
    "RespExpectKeysize",
    "InitEndedDHKeyCheck",
    "RespSentRandom",
    "InitSendDHKeyCheck",
    "RespSentConfirm",
    "InitEndedStep2",
    "RespDoLegPairing",
    "InitSecOOBSendRandom",
    "RespUserProceed",
    "InitDoneSecOOBexchange",
    "InitWaitOOBOutput",
    "InitWaitOOBInput",
    "RespOOBchannel" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secOOBio_legPEio_auth_init_proof : secOOBio_legPEio_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_legPEio_auth_init.deep rfl (by decide +kernel)

theorem secOOBio_legPEio_auth_resp_proof : secOOBio_legPEio_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_legPEio_auth_resp.deep rfl (by decide +kernel)

theorem secOOBio_legPEio_weaksecret_init_proof : secOOBio_legPEio_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_legPEio_weaksecret_init.deep rfl (by decide +kernel)

theorem secOOBio_legPEio_weaksecret_resp_proof : secOOBio_legPEio_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_legPEio_weaksecret_resp.deep rfl (by decide +kernel)

theorem secOOBio_legPEio_double_impersonation_proof : secOOBio_legPEio_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_legPEio_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBioLegPEio
