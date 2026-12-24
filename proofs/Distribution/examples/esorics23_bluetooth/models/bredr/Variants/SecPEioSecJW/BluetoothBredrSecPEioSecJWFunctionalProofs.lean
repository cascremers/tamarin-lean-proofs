import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEioSecJW.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecPEioSecJW

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secPEio_secJW_functional_refutation : ¬ secPEio_secJW_functional :=
  Bluetooth.Functionality.incompatible deep secPEio_secJW_functional.deep
    [ "InitiatorFinishedSecPairing",
      "InitEndedDHKeyCheck",
      "InitSendDHKeyCheck",
      "InitEndedStep2",
      "InitSecPESendRandom2",
      "InitSecPESendConfirm2",
      "InitSecPEEndPart1",
      "InitSecPESendRandom1",
      "InitSecPESendConfirm1",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecPEioSecJW
