import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBioLegOOB.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_SecOOBioLegOOB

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
    "LegOOBChannel",
    "InitDoneSecOOBexchange",
    "InitWaitOOBOutput",
    "InitWaitOOBInput",
    "RespOOBchannel" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secOOBio_legOOB_auth_init_proof : secOOBio_legOOB_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_legOOB_auth_init.deep rfl (by decide +kernel)

theorem secOOBio_legOOB_auth_resp_proof : secOOBio_legOOB_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_legOOB_auth_resp.deep rfl (by decide +kernel)

theorem secOOBio_legOOB_weaksecret_init_proof : secOOBio_legOOB_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_legOOB_weaksecret_init.deep rfl (by decide +kernel)

theorem secOOBio_legOOB_weaksecret_resp_proof : secOOBio_legOOB_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_legOOB_weaksecret_resp.deep rfl (by decide +kernel)

theorem secOOBio_legOOB_double_impersonation_proof : secOOBio_legOOB_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_legOOB_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBioLegOOB
