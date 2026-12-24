import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBiLegPEo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_SecOOBiLegPEo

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
    "RespOOBchannel" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secOOBi_legPEo_auth_init_proof : secOOBi_legPEo_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_legPEo_auth_init.deep rfl (by decide +kernel)

theorem secOOBi_legPEo_auth_resp_proof : secOOBi_legPEo_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_legPEo_auth_resp.deep rfl (by decide +kernel)

theorem secOOBi_legPEo_weaksecret_init_proof : secOOBi_legPEo_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_legPEo_weaksecret_init.deep rfl (by decide +kernel)

theorem secOOBi_legPEo_weaksecret_resp_proof : secOOBi_legPEo_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_legPEo_weaksecret_resp.deep rfl (by decide +kernel)

theorem secOOBi_legPEo_double_impersonation_proof : secOOBi_legPEo_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_legPEo_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBiLegPEo
