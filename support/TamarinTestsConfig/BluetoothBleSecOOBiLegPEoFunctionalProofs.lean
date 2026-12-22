import TamarinTestsConfig.BluetoothBleSecOOBiLegPEo
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecOOBiLegPEo

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem secOOBi_legPEo_functional_refutation : ¬ secOOBi_legPEo_functional :=
  Bluetooth.Functionality.incompatible deep secOOBi_legPEo_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBiLegPEo
