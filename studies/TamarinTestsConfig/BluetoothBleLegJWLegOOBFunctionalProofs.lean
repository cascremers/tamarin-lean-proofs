import TamarinTestsConfig.BluetoothBleLegJWLegOOB
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegJWLegOOB

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem legJW_legOOB_functional_refutation : ¬ legJW_legOOB_functional :=
  Bluetooth.Functionality.incompatible deep legJW_legOOB_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "LegOOBChannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegJWLegOOB
