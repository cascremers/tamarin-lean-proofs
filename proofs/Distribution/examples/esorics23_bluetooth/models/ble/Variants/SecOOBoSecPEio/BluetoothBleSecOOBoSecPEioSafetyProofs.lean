import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBoSecPEio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_SecOOBoSecPEio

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

theorem secOOBo_secPEio_auth_resp_proof : secOOBo_secPEio_auth_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBo_secPEio_auth_resp.deep rfl (by decide +kernel)

theorem secOOBo_secPEio_weaksecret_resp_proof : secOOBo_secPEio_weaksecret_resp :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBo_secPEio_weaksecret_resp.deep rfl (by decide +kernel)

theorem secOOBo_secPEio_double_impersonation_proof : secOOBo_secPEio_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBo_secPEio_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBoSecPEio
