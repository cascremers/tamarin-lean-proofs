import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEoLegOOB.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegPEoLegOOB

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem legPEo_legOOB_functional_refutation : ¬ legPEo_legOOB_functional :=
  Bluetooth.Functionality.incompatible deep legPEo_legOOB_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "LegOOBChannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEoLegOOB
