import TamarinTestsConfig.BluetoothBleSecOOBoLegPEo
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecOOBoLegPEo

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem secOOBo_legPEo_functional_refutation : ¬ secOOBo_legPEo_functional :=
  Bluetooth.Functionality.incompatible deep secOOBo_legPEo_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBoLegPEo
