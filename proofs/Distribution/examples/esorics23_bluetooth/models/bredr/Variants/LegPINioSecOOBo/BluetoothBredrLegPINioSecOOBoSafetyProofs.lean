import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINioSecOOBo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothClassicPairing_LegPINioSecOOBo

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "InitiatorFinishedLegPairing",
    "InitClaimantAuth2",
    "InitVerifierSendAuth2",
    "InitVerifierAuth1",
    "InitClaimantAuth1",
    "InitBeginAuth",
    "InitFinishedKeyDerivation",
    "InitSendCompRand",
    "InitDoLegPairing",
    "InitUserProceed",
    "RespTriggerUserInteraction" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem legPINio_secOOBo_auth_init_proof : legPINio_secOOBo_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPINio_secOOBo_auth_init.deep rfl (by decide +kernel)

theorem legPINio_secOOBo_weaksecret_init_proof : legPINio_secOOBo_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPINio_secOOBo_weaksecret_init.deep rfl (by decide +kernel)

theorem legPINio_secOOBo_double_impersonation_proof : legPINio_secOOBo_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPINio_secOOBo_double_impersonation.deep rfl (by decide +kernel)

end BluetoothClassicPairing_LegPINioSecOOBo
