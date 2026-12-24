import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCSecOOBo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothClassicPairing_SecNCSecOOBo

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "InitiatorFinishedSecPairing",
    "InitEndedDHKeyCheck",
    "InitSendDHKeyCheck",
    "InitEndedStep2",
    "InitUserProceed",
    "RespTriggerUserInteraction" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secNC_secOOBo_auth_init_proof : secNC_secOOBo_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secNC_secOOBo_auth_init.deep rfl (by decide +kernel)

theorem secNC_secOOBo_weaksecret_init_proof : secNC_secOOBo_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secNC_secOOBo_weaksecret_init.deep rfl (by decide +kernel)

theorem secNC_secOOBo_double_impersonation_proof : secNC_secOOBo_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secNC_secOOBo_double_impersonation.deep rfl (by decide +kernel)

end BluetoothClassicPairing_SecNCSecOOBo
