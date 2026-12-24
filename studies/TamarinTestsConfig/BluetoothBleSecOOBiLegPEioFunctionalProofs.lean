import TamarinTestsConfig.BluetoothBleSecOOBiLegPEio
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecOOBiLegPEio

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem secOOBi_legPEio_functional_refutation : ¬ secOOBi_legPEio_functional :=
  Bluetooth.Functionality.incompatible deep secOOBi_legPEio_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBiLegPEio
