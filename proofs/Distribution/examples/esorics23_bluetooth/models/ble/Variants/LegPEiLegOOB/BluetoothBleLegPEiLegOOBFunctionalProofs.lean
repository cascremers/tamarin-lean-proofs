import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEiLegOOB.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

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
