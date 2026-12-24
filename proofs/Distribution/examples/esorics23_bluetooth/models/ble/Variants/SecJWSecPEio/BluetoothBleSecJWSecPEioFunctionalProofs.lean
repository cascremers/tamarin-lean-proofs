import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWSecPEio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecJWSecPEio

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secJW_secPEio_functional_refutation : ¬ secJW_secPEio_functional :=
  Bluetooth.Functionality.incompatible deep secJW_secPEio_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespSecPESendConfirm2",
      "RespSecPEEndPart1",
      "RespSecPESendConfirm1",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecJWSecPEio
