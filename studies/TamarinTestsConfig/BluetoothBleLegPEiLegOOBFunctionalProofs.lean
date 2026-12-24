import TamarinTestsConfig.BluetoothBleLegPEiLegOOB
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegPEiLegOOB

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem legPEi_legOOB_functional_refutation : ¬ legPEi_legOOB_functional :=
  Bluetooth.Functionality.incompatible deep legPEi_legOOB_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "LegOOBChannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEiLegOOB
