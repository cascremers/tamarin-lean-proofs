import TamarinTestsConfig.BluetoothBleSecPEiLegOOB
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecPEiLegOOB

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem secPEi_legOOB_functional_refutation : ¬ secPEi_legOOB_functional :=
  Bluetooth.Functionality.incompatible deep secPEi_legOOB_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "LegOOBChannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecPEiLegOOB
