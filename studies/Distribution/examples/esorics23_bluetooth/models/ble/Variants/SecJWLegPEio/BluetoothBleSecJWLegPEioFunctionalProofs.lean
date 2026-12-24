import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWLegPEio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecJWLegPEio

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem secJW_legPEio_functional_refutation : ¬ secJW_legPEio_functional :=
  Bluetooth.Functionality.incompatible deep secJW_legPEio_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecJWLegPEio
