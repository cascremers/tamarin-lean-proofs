import TamarinTestsConfig.BluetoothBleSecPEioLegOOB
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecPEioLegOOB

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem secPEio_legOOB_functional_refutation : ¬ secPEio_legOOB_functional :=
  Bluetooth.Functionality.incompatible deep secPEio_legOOB_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "LegOOBChannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecPEioLegOOB
