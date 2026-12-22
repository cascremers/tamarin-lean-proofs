import TamarinTestsConfig.BluetoothBredrSecPEioSecOOBio
import TamarinTestsConfig.BluetoothSafetyProofs

namespace BluetoothClassicPairing_SecPEioSecOOBio

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "InitiatorFinishedSecPairing",
    "ResponderFinishedSecPairing",
    "InitEndedDHKeyCheck",
    "RespEndedDHKeyCheck",
    "InitSendDHKeyCheck",
    "RespEndedStep2",
    "InitEndedStep2",
    "RespDoneSecOOBexchange",
    "InitSecPESendRandom2",
    "RespWaitOOBOutput",
    "RespWaitOOBInput",
    "InitOOBchannel",
    "InitSecPESendConfirm2",
    "InitSecPEEndPart1",
    "InitSecPESendRandom1",
    "InitSecPESendConfirm1",
    "InitUserProceed",
    "RespTriggerUserInteraction" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secPEio_secOOBio_auth_init_proof : secPEio_secOOBio_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secPEio_secOOBio_auth_init.deep rfl (by decide +kernel)

theorem secPEio_secOOBio_auth_resp_proof : secPEio_secOOBio_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secPEio_secOOBio_auth_resp.deep rfl (by decide +kernel)

theorem secPEio_secOOBio_weaksecret_init_proof : secPEio_secOOBio_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secPEio_secOOBio_weaksecret_init.deep rfl (by decide +kernel)

theorem secPEio_secOOBio_weaksecret_resp_proof : secPEio_secOOBio_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secPEio_secOOBio_weaksecret_resp.deep rfl (by decide +kernel)

theorem secPEio_secOOBio_double_impersonation_proof : secPEio_secOOBio_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secPEio_secOOBio_double_impersonation.deep rfl (by decide +kernel)

end BluetoothClassicPairing_SecPEioSecOOBio
