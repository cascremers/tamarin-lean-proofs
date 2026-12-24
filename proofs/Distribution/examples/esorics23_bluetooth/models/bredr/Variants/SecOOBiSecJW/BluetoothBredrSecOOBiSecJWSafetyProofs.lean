import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBiSecJW.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothClassicPairing_SecOOBiSecJW

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "InitiatorFinishedSecPairing",
    "InitEndedDHKeyCheck",
    "InitSendDHKeyCheck",
    "InitEndedStep2",
    "InitSecOOBSendRandom",
    "InitDoneSecOOBexchange",
    "InitWaitOOBOutput",
    "RespOOBchannel" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secOOBi_secJW_auth_init_proof : secOOBi_secJW_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_secJW_auth_init.deep rfl (by decide +kernel)

theorem secOOBi_secJW_weaksecret_init_proof : secOOBi_secJW_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_secJW_weaksecret_init.deep rfl (by decide +kernel)

theorem secOOBi_secJW_double_impersonation_proof : secOOBi_secJW_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBi_secJW_double_impersonation.deep rfl (by decide +kernel)

end BluetoothClassicPairing_SecOOBiSecJW
