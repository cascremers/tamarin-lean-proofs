import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWLegPEi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecJWLegPEi

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem secJW_legPEi_functional_refutation : ¬ secJW_legPEi_functional :=
  Bluetooth.Functionality.incompatible deep secJW_legPEi_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecJWLegPEi
