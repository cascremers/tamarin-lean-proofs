import TamarinTestsConfig.BluetoothBleSecOOBoLegPEi
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecOOBoLegPEi

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem secOOBo_legPEi_functional_refutation : ¬ secOOBo_legPEi_functional :=
  Bluetooth.Functionality.incompatible deep secOOBo_legPEi_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBoLegPEi
