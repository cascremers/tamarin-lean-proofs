import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWSecPEi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecJWSecPEi

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secJW_secPEi_functional_refutation : ¬ secJW_secPEi_functional :=
  Bluetooth.Functionality.incompatible deep secJW_secPEi_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespSecPESendConfirm2",
      "RespSecPEEndPart1",
      "RespSecPESendConfirm1",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecJWSecPEi
