import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEiSecOOBio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_LegPEiSecOOBio

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "InitiatorFinishedLegPairing",
    "ResponderFinishedSecPairing",
    "InitExpectKeysize",
    "RespSecExpectKeysize",
    "InitDonePairing",
    "RespEndedDHKeyCheck",
    "InitSentRandom",
    "RespEndedStep2",
    "InitSentConfirm",
    "RespDoneSecOOBexchange",
    "InitDoLegPairing",
    "RespWaitOOBOutput",
    "RespWaitOOBInput",
    "InitOOBchannel",
    "InitUserProceed",
    "RespTriggerUserInteraction" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem legPEi_secOOBio_auth_init_proof : legPEi_secOOBio_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPEi_secOOBio_auth_init.deep rfl (by decide +kernel)

theorem legPEi_secOOBio_auth_resp_proof : legPEi_secOOBio_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPEi_secOOBio_auth_resp.deep rfl (by decide +kernel)

theorem legPEi_secOOBio_weaksecret_init_proof : legPEi_secOOBio_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPEi_secOOBio_weaksecret_init.deep rfl (by decide +kernel)

theorem legPEi_secOOBio_weaksecret_resp_proof : legPEi_secOOBio_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPEi_secOOBio_weaksecret_resp.deep rfl (by decide +kernel)

theorem legPEi_secOOBio_double_impersonation_proof : legPEi_secOOBio_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPEi_secOOBio_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEiSecOOBio
