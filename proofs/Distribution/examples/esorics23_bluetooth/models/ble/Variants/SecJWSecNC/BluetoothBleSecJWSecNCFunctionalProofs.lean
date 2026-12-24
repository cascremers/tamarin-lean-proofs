import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWSecNC.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecJWSecNC

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secJW_secNC_functional_refutation : ¬ secJW_secNC_functional :=
  Bluetooth.Functionality.incompatible deep secJW_secNC_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecJWSecNC
