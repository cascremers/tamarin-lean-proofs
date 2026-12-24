import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWLegPEi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegJWLegPEi

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem legJW_legPEi_functional_refutation : ¬ legJW_legPEi_functional :=
  Bluetooth.Functionality.incompatible deep legJW_legPEi_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegJWLegPEi
