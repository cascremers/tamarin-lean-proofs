import TamarinTestsConfig.BluetoothBleLegJWLegPEo
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegJWLegPEo

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem legJW_legPEo_functional_refutation : ¬ legJW_legPEo_functional :=
  Bluetooth.Functionality.incompatible deep legJW_legPEo_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegJWLegPEo
