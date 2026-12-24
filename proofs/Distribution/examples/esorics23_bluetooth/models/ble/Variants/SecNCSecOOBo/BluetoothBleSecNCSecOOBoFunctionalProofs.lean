import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCSecOOBo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecNCSecOOBo

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secNC_secOOBo_functional_refutation : ¬ secNC_secOOBo_functional :=
  Bluetooth.Functionality.incompatible deep secNC_secOOBo_functional.deep
    [ "InitiatorFinishedSecPairing",
      "InitSecExpectKeysize",
      "InitEndedDHKeyCheck",
      "InitSendDHKeyCheck",
      "InitEndedStep2",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecNCSecOOBo
