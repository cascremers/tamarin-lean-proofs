import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINoSecOOBo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothClassicPairing_LegPINoSecOOBo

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

theorem legPINo_secOOBo_auth_init_proof : legPINo_secOOBo_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPINo_secOOBo_auth_init.deep rfl (by decide +kernel)

theorem legPINo_secOOBo_weaksecret_init_proof : legPINo_secOOBo_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPINo_secOOBo_weaksecret_init.deep rfl (by decide +kernel)

theorem legPINo_secOOBo_double_impersonation_proof : legPINo_secOOBo_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing legPINo_secOOBo_double_impersonation.deep rfl (by decide +kernel)

end BluetoothClassicPairing_LegPINoSecOOBo
