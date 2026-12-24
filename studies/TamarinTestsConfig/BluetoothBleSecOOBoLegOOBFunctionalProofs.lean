import TamarinTestsConfig.BluetoothBleSecOOBoLegOOB
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecOOBoLegOOB

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem secOOBo_legOOB_functional_refutation : ¬ secOOBo_legOOB_functional :=
  Bluetooth.Functionality.incompatible deep secOOBo_legOOB_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "LegOOBChannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBoLegOOB
