import TamarinTestsConfig.BluetoothBleSecOOBiLegOOB
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecOOBiLegOOB

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem secOOBi_legOOB_functional_refutation : ¬ secOOBi_legOOB_functional :=
  Bluetooth.Functionality.incompatible deep secOOBi_legOOB_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "LegOOBChannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBiLegOOB
