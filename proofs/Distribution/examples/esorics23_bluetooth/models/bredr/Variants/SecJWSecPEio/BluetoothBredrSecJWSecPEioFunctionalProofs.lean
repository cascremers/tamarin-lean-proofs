import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecJWSecPEio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecJWSecPEio

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secJW_secPEio_functional_refutation : ¬ secJW_secPEio_functional :=
  Bluetooth.Functionality.incompatible deep secJW_secPEio_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespSecPESendConfirm2",
      "RespSecPEEndPart1",
      "RespSecPESendConfirm1",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecJWSecPEio
