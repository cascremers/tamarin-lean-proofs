import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCSecOOBi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecNCSecOOBi

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secNC_secOOBi_functional_refutation : ¬ secNC_secOOBi_functional :=
  Bluetooth.Functionality.incompatible deep secNC_secOOBi_functional.deep
    [ "InitiatorFinishedSecPairing",
      "InitEndedDHKeyCheck",
      "InitSendDHKeyCheck",
      "InitEndedStep2",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecNCSecOOBi
