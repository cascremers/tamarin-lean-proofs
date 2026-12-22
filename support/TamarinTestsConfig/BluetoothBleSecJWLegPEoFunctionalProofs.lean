import TamarinTestsConfig.BluetoothBleSecJWLegPEo
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecJWLegPEo

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem secJW_legPEo_functional_refutation : ¬ secJW_legPEo_functional :=
  Bluetooth.Functionality.incompatible deep secJW_legPEo_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecJWLegPEo
