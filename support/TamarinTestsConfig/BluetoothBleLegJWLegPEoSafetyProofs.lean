import TamarinTestsConfig.BluetoothBleLegJWLegPEo
import TamarinTestsConfig.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_LegJWLegPEo

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "ResponderFinishedLegPairing",
    "RespExpectKeysize",
    "RespSentRandom",
    "RespSentConfirm",
    "RespDoLegPairing",
    "RespUserProceed" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem legJW_legPEo_auth_resp_proof : legJW_legPEo_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing legJW_legPEo_auth_resp.deep rfl (by decide +kernel)

theorem legJW_legPEo_weaksecret_resp_proof : legJW_legPEo_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing legJW_legPEo_weaksecret_resp.deep rfl (by decide +kernel)

theorem legJW_legPEo_double_impersonation_proof : legJW_legPEo_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing legJW_legPEo_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_LegJWLegPEo
