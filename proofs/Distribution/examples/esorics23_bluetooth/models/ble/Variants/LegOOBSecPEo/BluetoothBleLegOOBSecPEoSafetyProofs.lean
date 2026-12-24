import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBSecPEo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_LegOOBSecPEo

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "ResponderFinishedSecPairing",
    "RespSecExpectKeysize",
    "RespEndedDHKeyCheck",
    "RespEndedStep2",
    "RespSecPESendConfirm2",
    "RespSecPEEndPart1",
    "RespSecPESendConfirm1",
    "RespUserProceed" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem legOOB_secPEo_auth_resp_proof : legOOB_secPEo_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing legOOB_secPEo_auth_resp.deep rfl (by decide +kernel)

theorem legOOB_secPEo_weaksecret_resp_proof : legOOB_secPEo_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing legOOB_secPEo_weaksecret_resp.deep rfl (by decide +kernel)

theorem legOOB_secPEo_double_impersonation_proof : legOOB_secPEo_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing legOOB_secPEo_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_LegOOBSecPEo
