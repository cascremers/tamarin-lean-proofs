import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCSecOOBio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecNCSecOOBio

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secNC_secOOBio_functional_refutation : ¬ secNC_secOOBio_functional :=
  Bluetooth.Functionality.incompatible deep secNC_secOOBio_functional.deep
    [ "InitiatorFinishedSecPairing",
      "InitSecExpectKeysize",
      "InitEndedDHKeyCheck",
      "InitSendDHKeyCheck",
      "InitEndedStep2",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecNCSecOOBio
