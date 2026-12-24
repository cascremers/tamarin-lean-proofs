import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEoSecOOBo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecPEoSecOOBo

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secPEo_secOOBo_functional_refutation : ¬ secPEo_secOOBo_functional :=
  Bluetooth.Functionality.incompatible deep secPEo_secOOBo_functional.deep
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

end BluetoothClassicPairing_SecPEoSecOOBo
