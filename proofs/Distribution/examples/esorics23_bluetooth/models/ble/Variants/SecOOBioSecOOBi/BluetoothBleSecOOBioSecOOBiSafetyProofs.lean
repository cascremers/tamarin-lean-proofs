import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBioSecOOBi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs

namespace BluetoothLowEnergyPairing_SecOOBioSecOOBi

/-- Each rule producing one of these names requires another name in the list. -/
private def missing : List String :=
  [ "InitiatorFinishedSecPairing",
    "InitSecExpectKeysize",
    "InitEndedDHKeyCheck",
    "InitSendDHKeyCheck",
    "InitEndedStep2",
    "InitSecOOBSendRandom",
    "InitDoneSecOOBexchange",
    "InitWaitOOBOutput",
    "InitWaitOOBInput",
    "RespOOBchannel",
    "RespWaitOOBOutput",
    "RespWaitOOBInout" ]

private theorem closedMissing : Bluetooth.Functionality.closed deep missing = true := by
  decide +kernel

theorem secOOBio_secOOBi_auth_init_proof : secOOBio_secOOBi_auth_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_secOOBi_auth_init.deep rfl (by decide +kernel)

theorem secOOBio_secOOBi_weaksecret_init_proof : secOOBio_secOOBi_weaksecret_init :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_secOOBi_weaksecret_init.deep rfl (by decide +kernel)

theorem secOOBio_secOOBi_double_impersonation_proof : secOOBio_secOOBi_double_impersonation :=
  Bluetooth.Safety.of_closed deep missing closedMissing secOOBio_secOOBi_double_impersonation.deep rfl (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBioSecOOBi
